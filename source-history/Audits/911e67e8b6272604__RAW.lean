import CannasHarness.Chapter21ActualHW16HermitianConjugationGenerator

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped ContDiff Matrix Matrix.Norms.Operator
open NormedSpace CannasHarness.Smooth.Ch21HW16
namespace CannasHarness.Audit.HW16_5

variable {n : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ
local notation "U" => Matrix.unitaryGroup (Fin n) ℂ
local notation "H" => selfAdjoint M
attribute [local instance] hw16MatrixContinuousStar

theorem literalUnitaryExponentialCurve (X : M) (hX : Xᴴ = -X) :
    (∀ t : ℝ, exp (t • X) ∈ U) ∧
    (∀ s t : ℝ, exp ((s+t) • X) = exp (s • X) * exp (t • X)) ∧
    HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
  refine ⟨hw16Exponential_is_unitary X hX,?_,hw16UnitaryExpCurve_hasDerivAt_zero X hX⟩
  intro s t
  exact congrArg (fun A : U => (A:M)) (hw16UnitaryExpCurve_add X hX s t)

theorem literalPrintedConjugationGenerator (X : M) (hX : Xᴴ = -X) (ξ : M) :
    HasDerivAt (fun t : ℝ => exp (t • X) * ξ * (exp (t • X))⁻¹) (X*ξ-ξ*X) 0 := by
  have h : (fun t : ℝ => exp (t • X) * ξ * (exp (t • X))⁻¹) =
      hw16ExponentialConjugation X hX ξ := by
    funext t
    exact (hw16UnitaryConjugate_eq_inverse (hw16UnitaryExpCurve X hX t) ξ).symm
  rw [h]
  exact homework16_5_actual_matrix_conjugation_generator X hX ξ

theorem literalHermitianFlowGeneratesSmoothCommutator (X : M) (hX : Xᴴ = -X) :
    ContDiff ℝ ∞ (hw16HermitianGenerator X hX) ∧
    (∀ ξ : H, (hw16HermitianGenerator X hX ξ : M) = X*(ξ:M)-(ξ:M)*X) ∧
    (∀ ξ : H, HasDerivAt (hw16ActualHermitianOrbit X hX ξ) (hw16HermitianGenerator X hX ξ) 0) ∧
    (∀ (ξ : H) (s t : ℝ), hw16ActualHermitianOrbit X hX ξ (s+t) =
      hw16ActualHermitianOrbit X hX (hw16ActualHermitianOrbit X hX ξ t) s) :=
  ⟨hw16HermitianGenerator_smooth X hX,hw16HermitianGenerator_coe X hX,
    homework16_5_actual_Hermitian_conjugation_generator X hX, hw16ActualHermitianOrbit_add X hX⟩

#print axioms literalUnitaryExponentialCurve
#print axioms literalPrintedConjugationGenerator
#print axioms literalHermitianFlowGeneratesSmoothCommutator
end CannasHarness.Audit.HW16_5
