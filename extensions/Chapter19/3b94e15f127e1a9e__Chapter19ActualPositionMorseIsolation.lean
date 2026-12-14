import CannasHarness.Chapter19ActualPositionOnlyCriticalPaths
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! The actual first and second Fréchet derivatives of a position-only
potential; isolated critical points from the true local inverse theorem. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter ContinuousLinearMap
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch19PositionOnly

open Ch19ActualLegendre (Covector invertible_of_bijective)
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualHessian (F : E → ℝ) (x : E) : E →L[ℝ] Covector E :=
  fderiv ℝ (fderiv ℝ F) x

def MorseOn (U : Set E) (F : E → ℝ) : Prop :=
  ∀ x ∈ criticalSet U F, Bijective (actualHessian F x)

def linearTilt (F : E → ℝ) (ℓ : Covector E) (x : E) : ℝ := F x - ℓ x

theorem linearTilt_fderiv {F : E → ℝ} {x : E} (hF : DifferentiableAt ℝ F x)
    (ℓ : Covector E) :
    fderiv ℝ (linearTilt F ℓ) x = fderiv ℝ F x - ℓ := by
  unfold linearTilt
  rw [fderiv_fun_sub hF ℓ.differentiableAt, ℓ.fderiv]

theorem linearTilt_hessian {U : Set E} (hU : IsOpen U)
    {F : E → ℝ} (hF : ContDiffOn ℝ 1 F U) {x : E} (hx : x ∈ U) (ℓ : Covector E) :
    actualHessian (linearTilt F ℓ) x = actualHessian F x := by
  have he : fderiv ℝ (linearTilt F ℓ) =ᶠ[𝓝 x] (fun y => fderiv ℝ F y - ℓ) :=
    Filter.Eventually.mono (hU.mem_nhds hx) (fun y hy =>
      linearTilt_fderiv (((hF y hy).contDiffAt (hU.mem_nhds hy)).differentiableAt one_ne_zero) ℓ)
  unfold actualHessian
  rw [he.fderiv_eq, fderiv_sub_const]

theorem linearTilt_contDiffOn {F : E → ℝ} {U : Set E} {k : ℕ∞ω}
    (hF : ContDiffOn ℝ k F U) (ℓ : Covector E) :
    ContDiffOn ℝ k (linearTilt F ℓ) U :=
  hF.sub ℓ.contDiff.contDiffOn

theorem criticalSet_isDiscrete_of_MorseOn [FiniteDimensional ℝ E]
    {U : Set E} (hU : IsOpen U) {F : E → ℝ} (hF : ContDiffOn ℝ 2 F U)
    (hm : MorseOn U F) : IsDiscrete (criticalSet U F) := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hD : ContDiffOn ℝ 1 (fderiv ℝ F) U :=
    hF.fderiv_of_isOpen hU (by decide)
  apply isDiscrete_iff_forall_exists_isOpen.mpr
  intro x hx
  have hxU : x ∈ U := hx.1
  obtain ⟨L,hL⟩ := invertible_of_bijective (hm x hx)
  have hG : HasStrictFDerivAt (fderiv ℝ F) (L : E →L[ℝ] Covector E) x := by
    rw [hL]
    exact ((hD x hxU).contDiffAt (hU.mem_nhds hxU)).hasStrictFDerivAt one_ne_zero
  let e := hG.toOpenPartialHomeomorph (fderiv ℝ F)
  have hxS : x ∈ e.source := hG.mem_toOpenPartialHomeomorph_source
  refine ⟨e.source,e.open_source,?_⟩
  ext y
  constructor
  · intro hy
    have hu : e y = e x := (hy.2.2 : fderiv ℝ F y = 0).trans hx.2.symm
    exact mem_singleton_iff.mpr (e.injOn hy.1 hxS hu)
  · intro h
    have h' : y = x := mem_singleton_iff.mp h
    subst y
    exact ⟨hxS,hx⟩

#print axioms linearTilt_hessian
#print axioms criticalSet_isDiscrete_of_MorseOn

end CannasHarness.Smooth.Ch19PositionOnly
