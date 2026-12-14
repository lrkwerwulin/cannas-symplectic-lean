import CannasHarness.Chapter26ActualSOIdentityCayleySmooth

open CannasHarness.Smooth.Ch26Orthogonal
open Matrix
open scoped ContDiff Matrix.Norms.Operator

noncomputable section
variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => (Matrix.specialOrthogonalGroup n ℝ)
local notation "S" => ActualSkew n

example (A : S) : A.valᵀ = -A.val := A.2

theorem raw_SO_identity_chart_and_exact_domains :
    ∃ C : OpenPartialHomeomorph G S,
      (1 : G) ∈ C.source ∧ C (1 : G) = 0 ∧
      C.source = {Q : G | IsUnit (Q.val+1).det} ∧
      C.target = {A : S | IsUnit (1-A.val).det} ∧
      (∀ Q : G, Q ∈ C.source → (C Q).val = (Q.val-1)*(Q.val+1)⁻¹) ∧
      (∀ A : S, A ∈ C.target → (C.symm A).val = (1+A.val)*(1-A.val)⁻¹) :=
  ⟨actualSOIdentityCayleyChart n,(actualSOIdentityCayleyChart_at_one (n := n)).1,
    (actualSOIdentityCayleyChart_at_one (n := n)).2,rfl,rfl,soCayleyToSkew_val,soCayleyFromSkew_val⟩

theorem raw_actual_SO_matrix_parametrization_smooth (A : S) (h : IsUnit (1-A.val).det) :
    ContDiffAt ℝ ∞ (fun B : S => ((actualSOIdentityCayleyChart n).symm B).val) A :=
  actualSO_cayley_parametrization_smooth A h

theorem raw_actual_SO_matrix_derivative_at_zero :
    HasFDerivAt (fun B : S => ((actualSOIdentityCayleyChart n).symm B).val)
      ((2:ℝ) • (actualSkewMatrices n).subtypeL) (0 : S) :=
  actualSO_cayley_parametrization_at_zero

#print axioms raw_SO_identity_chart_and_exact_domains
#print axioms raw_actual_SO_matrix_parametrization_smooth
#print axioms raw_actual_SO_matrix_derivative_at_zero
