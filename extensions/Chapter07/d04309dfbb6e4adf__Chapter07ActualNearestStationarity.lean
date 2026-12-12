import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Narrow analytic entry to a compact manifold neighborhood retraction.
It uses the actual nearest-point stationary covector and the IFT, rather
than importing or rebuilding the large historical normal-atlas closure. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace

namespace CannasHarness.Chapter07ActualNearestStationarity
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "Dul" => (F→L[ℝ]ℝ)

/-- Actual bounded transpose of the off-diagonal Euclidean pairing.
No inner product on the chart model F is required. -/
def ambientPairing (L : F→L[ℝ]E) : E→L[ℝ]Dul :=
  ((ContinuousLinearMap.compL ℝ F E ℝ).flip L).comp (innerSL ℝ)

def gram (L : F→L[ℝ]E) : F→L[ℝ]Dul := (ambientPairing L).comp L

theorem gram_apply (L : F→L[ℝ]E) (u v : F) : gram L u v=inner ℝ (L u) (L v) :=
  innerSL_apply_apply ℝ (L u) (L v)

theorem gram_injective {L : F→L[ℝ]E} (hL : Injective L) : Injective (gram L) := by
  intro u v huv
  have hz : gram L (u-v)=0 := by rw [map_sub,huv,sub_self]
  have h0 : inner ℝ (L (u-v)) (L (u-v))=0 := by
    simpa only [gram_apply,_root_.zero_apply] using congrArg (fun a : Dul=>a (u-v)) hz
  have hLz : L (u-v)=0 := (inner_self_eq_zero.mp h0)
  have huv' : u-v=0 := hL (hLz.trans (map_zero L).symm)
  exact sub_eq_zero.mp huv'

/-- Invertibility is derived from positive definiteness on the actual
injective derivative, not assumed for the stationary equation. -/
def gramEquiv [FiniteDimensional ℝ F] {L : F→L[ℝ]E} (hL : Injective L) : F≃L[ℝ]Dul := by
  let dualE : Module.Dual ℝ F ≃ₗ[ℝ] Dul := LinearMap.toContinuousLinearMap
  letI : FiniteDimensional ℝ Dul := dualE.finiteDimensional
  have hd : Module.finrank ℝ F=Module.finrank ℝ Dul :=
    (Subspace.dual_finrank_eq (K:=ℝ) (V:=F)).symm.trans dualE.finrank_eq
  exact ((gram L).toLinearMap.linearEquivOfInjective (gram_injective hL) hd).toContinuousLinearEquiv

theorem gramEquiv_apply [FiniteDimensional ℝ F] {L : F→L[ℝ]E} (hL : Injective L) (u : F) :
    gramEquiv hL u=gram L u := rfl

/-- Half the literal spatial derivative of the squared distance. -/
def stationaryCovector (g : F→E) (p : E×F) : Dul :=
  (innerSL ℝ (g p.2-p.1)).comp (fderiv ℝ g p.2)

theorem stationaryCovector_contDiffOn {g : F→E} {D : Set F}
    (hD : IsOpen D) (hg : ContDiffOn ℝ ∞ g D) :
    ContDiffOn ℝ ∞ (stationaryCovector g) ((univ : Set E)×ˢD) := by
  have hX : ContDiffOn ℝ ∞ (fun p : E×F=>g p.2-p.1) (univ×ˢD) :=
    (hg.comp contDiff_snd.contDiffOn (fun _ h=>h.2)).sub contDiff_fst.contDiffOn
  have hDg : ContDiffOn ℝ ∞ (fderiv ℝ g) D :=
    hg.fderiv_of_isOpen hD (by rw [ENat.coe_top_add_one])
  exact ((innerSL ℝ (E:=E)).contDiff.comp_contDiffOn hX).clm_comp
    (hDg.comp contDiff_snd.contDiffOn (fun _ h=>h.2))

@[simp] theorem stationaryCovector_base (g : F→E) (x : F) :
    stationaryCovector g (g x,x)=0 := by
  simp [stationaryCovector]

/-- The actual derivative at the chart point on the embedded image.
The varying second derivative term vanishes because the displacement
is zero, leaving precisely the positive Gram operator. -/
theorem stationaryCovector_hasFDerivAt_base {g : F→E} {x : F}
    (hg : ContDiffAt ℝ ∞ g x) :
    let L := fderiv ℝ g x
    HasFDerivAt (stationaryCovector g)
      ((ambientPairing L).comp ((L.comp (ContinuousLinearMap.snd ℝ E F))-ContinuousLinearMap.fst ℝ E F))
      (g x,x) := by
  let L := fderiv ℝ g x
  let p := (g x,x)
  let Q := (L.comp (ContinuousLinearMap.snd ℝ E F))-ContinuousLinearMap.fst ℝ E F
  have hg₁ := (hg.differentiableAt (by simp)).hasFDerivAt
  have hx : HasFDerivAt (fun z : E×F=>g z.2-z.1) Q p :=
    (hg₁.comp p (ContinuousLinearMap.snd ℝ E F).hasFDerivAt).sub
      (ContinuousLinearMap.fst ℝ E F).hasFDerivAt
  have hB := (innerSL ℝ (E:=E)).hasFDerivAt.comp p hx
  have hL : ContDiffAt ℝ ∞ (fderiv ℝ g) x :=
    hg.fderiv_right (by rw [ENat.coe_top_add_one])
  have hd := ((hL.differentiableAt (by simp)).hasFDerivAt).comp p
    (ContinuousLinearMap.snd ℝ E F).hasFDerivAt
  have hR := hB.clm_comp hd
  apply hR.congr_fderiv
  apply ContinuousLinearMap.ext
  intro v
  apply ContinuousLinearMap.ext
  intro w
  change _=ambientPairing L (Q v) w
  simp [ambientPairing,p,L,Q,innerSL_apply_apply]
  rfl

/-- The partial derivative in the real chart variable is the SAME Gram
operator and is invertible for an actual immersion. -/
theorem stationaryCovector_partial_base {g : F→E} {x : F} (hg : ContDiffAt ℝ ∞ g x) :
    (fderiv ℝ (stationaryCovector g) (g x,x)).comp (ContinuousLinearMap.inr ℝ E F)=
      gram (fderiv ℝ g x) := by
  rw [(stationaryCovector_hasFDerivAt_base hg).fderiv]
  ext u v
  simp [gram]

/-- A genuine local minimum of the original squared ambient distance
satisfies the original stationary equation. This is Fermat, not an
assumed least-squares normal condition. -/
theorem stationaryCovector_zero_of_localMin {g : F→E} {x : F} {q : E}
    (hg : DifferentiableAt ℝ g x)
    (hMin : IsLocalMin (fun y=>‖g y-q‖^2) x) :
    stationaryCovector g (q,x)=0 := by
  have h := hMin.hasFDerivAt_eq_zero (hg.hasFDerivAt.sub_const q).norm_sq
  change (2:ℕ) • stationaryCovector g (q,x)=0 at h
  have h' : (2:ℝ) • stationaryCovector g (q,x)=0 := by
    simpa only [two_nsmul,two_smul] using h
  exact (smul_eq_zero.mp h').resolve_left (by norm_num)

#print axioms gram_injective
#print axioms gramEquiv_apply
#print axioms stationaryCovector_hasFDerivAt_base
#print axioms stationaryCovector_partial_base
#print axioms stationaryCovector_zero_of_localMin
end CannasHarness.Chapter07ActualNearestStationarity

