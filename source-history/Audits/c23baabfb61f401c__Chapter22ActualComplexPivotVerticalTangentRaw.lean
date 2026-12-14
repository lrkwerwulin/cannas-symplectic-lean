import CannasHarness.Chapter22ActualComplexPivotVerticalTangent

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Topology
open scoped Manifold ContDiff

namespace CannasHarness.RAW.Chapter22ActualComplexPivotVerticalTangent
open CannasHarness.Chapter22ActualComplexScalarPivotProduct
open CannasHarness.Chapter22ActualComplexPivotVerticalTangent

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "V" => ι → ℂ
local notation "R" => PivotResidual

theorem raw_original_complex_pivot_vertical_tangent (i : ι) (v : pivotVectorOpen i) :
    ∃ (D : V →L[ℂ] R i) (S : R i →L[ℂ] V),
      mfderiv 𝓘(ℂ,V) 𝓘(ℂ,R i) (fun w : pivotVectorOpen i => residualCoordinates i w.val) v = D ∧
      (∀ w : V, ∀ j : {j : ι // j ≠ i}, D w j =
        (w j.val * v.val i - v.val j.val * w i) / (v.val i)^2) ∧
      D.ker = Submodule.span ℂ {v.val} ∧
      (∀ r : R i, D (S r) = r ∧
        HasFDerivAt (fun s : R i => (joinPivotVector i (pivotCoordinate i v,s)).val) S r) ∧
      Module.finrank ℂ D.toLinearMap.range = Fintype.card {j : ι // j ≠ i} := by
  refine ⟨residualDifferential i v.val,fixedPivotSectionDifferential i (v.val i),
    residualOnPivot_mfderiv i v,fun w => residualDifferential_apply i v.val w v.property,
    residualDifferential_kernel i v.val v.property,?_,residualDifferential_rank i v.val v.property⟩
  intro r
  exact ⟨residualDifferential_right_inverse i v.val v.property r,
    fixedPivotSection_hasFDerivAt i v r⟩

omit [DecidableEq ι] in
theorem raw_actual_circle_phase_is_not_full_scalar_vertical (i : ι) (v : pivotVectorOpen i) :
    HasDerivAt (fun t : ℝ => Real.exp t • v.val) v.val 0 ∧
    HasDerivAt (fun t : ℝ => Complex.exp (Complex.I * (t : ℂ)) • v.val) (Complex.I • v.val) 0 ∧
    (∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1) ∧
    (¬ ∃ t : ℝ, t • (Complex.I • v.val) = v.val) :=
  ⟨actualRadialScalar_derivative v.val,actualCirclePhase_derivative v.val,
    actualCircleAngle_norm,radial_not_real_phase_line i v.val v.property⟩

#print axioms raw_original_complex_pivot_vertical_tangent
#print axioms raw_actual_circle_phase_is_not_full_scalar_vertical
end CannasHarness.RAW.Chapter22ActualComplexPivotVerticalTangent
