import CannasHarness.Chapter26ActualHW20NativeCPAffineInterface
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The original homogeneous projection is a genuine native submersion

The usual projection is defined on the same Euclidean punctured space
as the original logarithmic potential and the same previously verified
projective quotient. Its true chart derivative is the already audited
dehomogenization derivative. Explicit local sections pass through each
point of each original ray, so the tangent map is surjective.
-/

set_option autoImplicit false
set_option warningAsError true
set_option quotPrecheck false
set_option maxHeartbeats 4400000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch26HW20NativeCP
open Ch21HW16 Ch26HW20Hopf
open scoped CannasHarness.Smooth.Ch21HW16
open scoped CannasHarness.Smooth.Ch26HW20NativeCP

variable {n : ℕ}
local notation "N" => Fin (n+1)
local notation "E" => EuclideanSpace ℂ N
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "P" => HW20NativeCP n
local notation "F" => HW20CPModel n
local notation "IP" => 𝓘(ℝ,F)
local notation "IA" => 𝓘(ℝ,A)
local notation "IE" => 𝓘(ℝ,E)

/-- A total extension used only to express derivatives on the literal
punctured space. Its value at zero is never used in the assertions. -/
def hw20CPProjection (n : ℕ) (z : EuclideanSpace ℂ (Fin (n+1))) : HW20NativeCP n :=
  if hz : z ≠ 0 then hw20CPRay z hz
  else hw20CPRay (hw20CPRepresentative (0 : Fin (n+1)) 0)
    (hw20CPRepresentative_ne_zero _ _)

theorem hw20CPProjection_nonzero (z : E) (hz : z ≠ 0) :
    hw20CPProjection n z = hw20CPRay z hz := dif_pos hz

theorem hw20CP_pivot_nonzero (i : N) (z : E) (hi : z i ≠ 0) : z ≠ 0 :=
  fun h => hi (congrArg (fun v : E => v i) h)

theorem hw20CP_some_nonzero_pivot (z : E) (hz : z ≠ 0) : ∃ i : N, z i ≠ 0 := by
  by_contra! h
  apply hz
  apply WithLp.ofLp_injective
  exact funext h

theorem hw20CPRay_smul (c : ℂ) (hc : c ≠ 0) (z : E) (hz : z ≠ 0) :
    hw20CPRay (c • z) (smul_ne_zero hc hz) = hw20CPRay z hz := by
  unfold hw20CPRay
  apply (Projectivization.mk_eq_mk_iff' ℂ _ _ _ _).mpr
  exact ⟨c,(map_smul (hw20CPRawEquiv n) c z).symm⟩

theorem hw20CPProjection_chart_source (i : N) (z : E) (hi : z i ≠ 0) :
    hw20CPProjection n z ∈ (hw20CPAffine i).source := by
  rw [hw20CPProjection_nonzero z (hw20CP_pivot_nonzero i z hi)]
  exact (hw20CPAffine_ray_source i z _).mpr hi

theorem hw20CPProjection_chart (i : N) (z : E) (hi : z i ≠ 0) :
    hw20CPAffine i (hw20CPProjection n z) = bookDehomog i z := by
  rw [hw20CPProjection_nonzero z (hw20CP_pivot_nonzero i z hi),hw20CPAffine_ray]

theorem bookDehomog_contDiffAt_real (i : N) (z : E) (hi : z i ≠ 0) :
    ContDiffAt ℝ ∞ (bookDehomog i) z := by
  let e : E →L[ℝ] ℂ := (EuclideanSpace.proj (𝕜 := ℂ) i).restrictScalars ℝ
  have hh : ContDiffAt ℝ ∞ (fun w : E => (e w)⁻¹ • w) z :=
    (e.contDiff.contDiffAt.inv hi).smul contDiffAt_id
  exact ((bookPivotDrop i).restrictScalars ℝ).contDiff.contDiffAt.comp z hh

/-- Actual projection smoothness in the old projective atlas,
not smoothness declared by transporting the punctured topology. -/
theorem hw20CPProjection_contMDiffAt (z : E) (hz : z ≠ 0) :
    ContMDiffAt IE IP ∞ (hw20CPProjection n) z := by
  obtain ⟨i,hi⟩ := hw20CP_some_nonzero_pivot z hz
  have hf : ContMDiffAt IE IA ∞ (bookDehomog i) z :=
    (bookDehomog_contDiffAt_real i z hi).contMDiffAt
  have h := (hw20CPAffine_symm_contMDiff i).contMDiffAt.comp z hf
  apply h.congr_of_eventuallyEq
  have hopen : IsOpen {w : E | w i ≠ 0} :=
    isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℂ) i).continuous
  filter_upwards [hopen.mem_nhds hi] with w hw
  change hw20CPProjection n w = (hw20CPAffine i).symm (bookDehomog i w)
  rw [← hw20CPProjection_chart i w hw,(hw20CPAffine i).left_inv (hw20CPProjection_chart_source i w hw)]

theorem hw20CPProjection_contMDiffOn (n : ℕ) :
    ContMDiffOn 𝓘(ℝ,EuclideanSpace ℂ (Fin (n+1))) 𝓘(ℝ,HW20CPModel n) ∞
      (hw20CPProjection n) {z | z ≠ 0} :=
  fun z hz => (hw20CPProjection_contMDiffAt z hz).contMDiffWithinAt

/-- Literal chart chain rule for the true native ambient projection
on its entire nonzero pivot domain. -/
theorem hw20CPProjection_mfderiv_chart (i : N) (z : E) (hi : z i ≠ 0) :
    (show F →L[ℝ] A from mfderiv IP IA (hw20CPAffine i) (hw20CPProjection n z)).comp
      (show E →L[ℝ] F from mfderiv IE IP (hw20CPProjection n) z) =
        fderiv ℝ (bookDehomog i) z := by
  have h₁ := (hw20CPAffine_contMDiffAt i _ (hw20CPProjection_chart_source i z hi)).mdifferentiableAt (by simp)
  have h₂ := (hw20CPProjection_contMDiffAt z (hw20CP_pivot_nonzero i z hi)).mdifferentiableAt (by simp)
  have hc := mfderiv_comp z h₁ h₂
  have hopen : IsOpen {w : E | w i ≠ 0} :=
    isOpen_ne.preimage (EuclideanSpace.proj (𝕜 := ℂ) i).continuous
  have he : ((hw20CPAffine i) ∘ hw20CPProjection n) =ᶠ[𝓝 z] (bookDehomog i) :=
    Filter.eventuallyEq_of_mem (hopen.mem_nhds hi) (fun w hw => hw20CPProjection_chart i w hw)
  exact hc.symm.trans ((he.mfderiv_eq (I := IE) (I' := IA)).trans mfderiv_eq_fderiv)

def hw20CPLocalSection (i : N) (c : ℂ) (p : P) : E :=
  c • hw20CPRepresentative i (hw20CPAffine i p)

theorem hw20CPLocalSection_ne_zero (i : N) (c : ℂ) (hc : c ≠ 0) (p : P) :
    hw20CPLocalSection i c p ≠ 0 :=
  smul_ne_zero hc (hw20CPRepresentative_ne_zero i _)

theorem hw20CPLocalSection_contMDiffAt (i : N) (c : ℂ) (p : P) (hp : p ∈ (hw20CPAffine i).source) :
    ContMDiffAt IP IE ∞ (hw20CPLocalSection i c) p := by
  have hC : ContDiff ℝ ∞ (fun _ : A => c) := contDiff_const
  have hR : ContDiff ℝ ∞ (fun w : A => c • hw20CPRepresentative i w) :=
    hC.smul (hw20CPRepresentative_smooth i)
  exact hR.contMDiff.contMDiffAt.comp p (hw20CPAffine_contMDiffAt i p hp)

theorem hw20CPLocalSection_right (i : N) (c : ℂ) (hc : c ≠ 0) (p : P)
    (hp : p ∈ (hw20CPAffine i).source) :
    hw20CPProjection n (hw20CPLocalSection i c p) = p := by
  rw [hw20CPProjection_nonzero _ (hw20CPLocalSection_ne_zero i c hc p)]
  unfold hw20CPLocalSection
  rw [hw20CPRay_smul c hc _ (hw20CPRepresentative_ne_zero i _),
    hw20CPRay_representative,(hw20CPAffine i).left_inv hp]

/-- The explicit normalized local section can be rescaled to pass
through ANY specified nonzero representative of a projective point. -/
theorem hw20CPLocalSection_at_projection (i : N) (z : E) (hi : z i ≠ 0) :
    hw20CPLocalSection i (z i) (hw20CPProjection n z) = z := by
  unfold hw20CPLocalSection
  rw [hw20CPProjection_chart i z hi,hw20CPRepresentative_dehomog i z hi,
    smul_smul,mul_inv_cancel₀ hi,one_smul]

/-- The true native tangent map of the original projection is
surjective at every nonzero homogeneous point. -/
theorem hw20CPProjection_mfderiv_surjective (z : E) (hz : z ≠ 0) :
    Function.Surjective (mfderiv IE IP (hw20CPProjection n) z) := by
  obtain ⟨i,hi⟩ := hw20CP_some_nonzero_pivot z hz
  let q := hw20CPProjection n z
  let s := hw20CPLocalSection i (z i)
  let pr := hw20CPProjection n
  have hq : q ∈ (hw20CPAffine i).source := hw20CPProjection_chart_source i z hi
  have hs : MDifferentiableAt IP IE s q :=
    (hw20CPLocalSection_contMDiffAt i (z i) q hq).mdifferentiableAt (by simp)
  have he : s q = z := hw20CPLocalSection_at_projection i z hi
  have hp : MDifferentiableAt IE IP pr (s q) := by
    rw [he]
    exact (hw20CPProjection_contMDiffAt z hz).mdifferentiableAt (by simp)
  have hL : (pr ∘ s) =ᶠ[𝓝 q] id :=
    Filter.eventuallyEq_of_mem ((hw20CPAffine i).open_source.mem_nhds hq)
      (fun p h => hw20CPLocalSection_right i (z i) hi p h)
  let L : E →L[ℝ] F := mfderiv IE IP pr z
  let B : F →L[ℝ] E := mfderiv IP IE s q
  have hL' : (show E →L[ℝ] F from mfderiv IE IP pr (s q)) = L := by rw [he]
  have hd := mfderiv_comp q hp hs
  have hdl : (show F →L[ℝ] F from mfderiv IP IP (pr ∘ s) q) = L.comp B :=
    hd.trans (congrArg (fun V : E →L[ℝ] F => V.comp B) hL')
  have hh : L.comp B = ContinuousLinearMap.id ℝ F :=
    hdl.symm.trans ((hL.mfderiv_eq (I := IP) (I' := IP)).trans mfderiv_id)
  exact fun w => ⟨B w,congrArg (fun V : F →L[ℝ] F => V w) hh⟩

#print axioms hw20CPRay_smul
#print axioms hw20CPProjection_contMDiffOn
#print axioms hw20CPProjection_mfderiv_chart
#print axioms hw20CPLocalSection_right
#print axioms hw20CPLocalSection_at_projection
#print axioms hw20CPProjection_mfderiv_surjective
end CannasHarness.Smooth.Ch26HW20NativeCP
