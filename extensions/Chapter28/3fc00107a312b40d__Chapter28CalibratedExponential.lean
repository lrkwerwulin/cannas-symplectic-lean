import CannasHarness.Chapter28MomentProductDifferential

/-! An explicit interface for an ACTUAL smooth additive exponential with
native identity differential. It is not assumed for arbitrary Lie groups;
concrete Mathlib Circle products are constructed in separate modules. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CalibratedExponential
open CannasHarness.Chapter28MomentProductDifferential
variable {D G : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]

/-- A concrete smooth additive exponential, calibrated in the ORIGINAL
native identity tangent model. No choice of fake derivative is permitted. -/
structure CalibratedExponential (D G : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] where
  exp : D → G
  zero : exp 0 = 1
  add : ∀ x y, exp (x+y) = exp x * exp y
  smooth : ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ exp
  derivative_zero : (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) exp 0) =
    ContinuousLinearMap.id ℝ D

/-- Native exponential derivative in the fixed tangent model. -/
def exponentialDifferential (e : CalibratedExponential D G) (x : D) : D →L[ℝ] D :=
  mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) e.exp x

/-- The actual derivative of this exponential at ANY x is the native
right-translation of its calibrated identity derivative. -/
theorem exponential_mfderiv (e : CalibratedExponential D G) (x v : D) :
    (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) e.exp x) v = groupShift (e.exp x) v := by
  let a : D → D := fun y ↦ x+y
  let r : G → G := fun g ↦ g*e.exp x
  have ha : MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,D) a :=
    (show ContDiff ℝ ∞ a from contDiff_const.add contDiff_id).contMDiff.mdifferentiable (by simp)
  have hr : MDifferentiable 𝓘(ℝ,D) 𝓘(ℝ,D) r :=
    (show ContMDiff 𝓘(ℝ,D) 𝓘(ℝ,D) ∞ r from contMDiff_id.mul contMDiff_const).mdifferentiable (by simp)
  have hd : mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) a 0 = ContinuousLinearMap.id ℝ D := by
    rw [mfderiv_eq_fderiv]
    exact (hasFDerivAt_id (0 : D)).const_add x |>.fderiv
  have he : e.exp ∘ a = r ∘ e.exp := by
    funext y
    exact (e.add x y).trans (mul_comm _ _)
  have h := congrArg (fun f : D → G ↦ (show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) f 0)) he
  rw [mfderiv_comp 0 (e.smooth.mdifferentiableAt (by simp)) (ha 0),
    mfderiv_comp 0 (hr _) (e.smooth.mdifferentiableAt (by simp)),hd] at h
  have H := congrArg (fun T : D →L[ℝ] D ↦ T v) h
  change exponentialDifferential e (x+0) v =
    rightDifferential (e.exp x) (e.exp 0) (exponentialDifferential e 0 v) at H
  have hz : exponentialDifferential e 0 = ContinuousLinearMap.id ℝ D := e.derivative_zero
  rw [hz,add_zero,e.zero] at H
  exact H

/-- Exact native Maurer differential of an ACTUAL chosen exponential. -/
theorem exponential_groupLog (e : CalibratedExponential D G) (x v : D) :
    groupLog (e.exp x) ((show D →L[ℝ] D from mfderiv 𝓘(ℝ,D) 𝓘(ℝ,D) e.exp x) v) = v := by
  rw [exponential_mfderiv,groupLog_shift]

end CannasHarness.Chapter28CalibratedExponential
