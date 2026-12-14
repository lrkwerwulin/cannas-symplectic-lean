import CannasHarness.Chapter21ActualHW16NativeConjugationField
import Mathlib.Tactic.FinCases

/-! Separate literal checks of the actual native evaluation, actual
exponential and actual nonzero infinitesimal conjugation derivative. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold
open CannasHarness.Smooth.Ch21HW16 CannasHarness.Smooth.Ch21HW16.NativeConjugation
  CannasHarness.Smooth.Ch26FullUnitary

namespace IndependentHW16NativeAction
abbrev N := Fin 2
abbrev M := Matrix N N ℂ
abbrev G := Matrix.unitaryGroup N ℂ
abbrev H := selfAdjoint M
abbrev K := URealSkew N
abbrev IU := 𝓘(ℝ,K)
abbrev IH := 𝓘(ℝ,↥H)
abbrev IR := 𝓘(ℝ,ℝ)
attribute [local instance] hw16MatrixContinuousStar hw16HermitianUnitaryAction
attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold actualU_native_lieGroup
local instance : ContinuousSMul ℝ H :=
  inferInstanceAs (ContinuousSMul ℝ (selfAdjoint.submodule ℝ M))

def Xmat : M := Matrix.single 0 1 1 - Matrix.single 1 0 1
def X₀ : K :=
  ⟨Xmat,by
    change Xmatᴴ = -Xmat
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Xmat,Matrix.conjTranspose_apply]⟩
def X : GroupLieAlgebra IU G := X₀

def Λ (i : N) : ℂ := if i = 0 then 2 else 5
def ξ : H :=
  ⟨Matrix.diagonal Λ,by
    change star (Matrix.diagonal Λ : M) = Matrix.diagonal Λ
    rw [Matrix.star_eq_conjTranspose]
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Λ,Matrix.conjTranspose_apply]⟩

theorem raw_joint_native_evaluation_and_flow :
    ContMDiff ((IU).prod IH) IH ∞ (fun p : G × H => p.1 • p.2) ∧
    ContMDiff ((IR).prod IH) IH ∞ (fun p : ℝ × H => hw16NativeUnitaryExp X p.1 • p.2) :=
  ⟨hw16NativeConjugationEval_smooth,hw16NativeConjugationFlow_smooth X⟩

/-- The old literal exponential in the original native unitary atlas
has the literal nonzero identity derivative in its chosen coordinates. -/
theorem raw_actual_exp_derivative_entry :
    (show K from (mfderiv IR IU (hw16UnitaryExpCurve X₀.val X₀.property) 0) (1:ℝ)).val 1 0 = -1 := by
  have h := congrArg (fun v : K => v.val 1 0) (hw16NativeUnitaryExp_mfderiv_zero X)
  exact h.trans (by norm_num [X,X₀,Xmat])

/-- The native derivative of the original action at the unitary identity
is the nonzero commutator, with the actual AB−BA sign. -/
theorem raw_actual_fundamental_derivative_entry :
    (show H from (mfderiv IU IH (fun A : G => A • ξ) 1) X).val 0 1 = 3 := by
  change (hw16NativeConjugationField X ξ).val 0 1 = 3
  rw [hw16NativeConjugationField_matrix]
  norm_num [X,X₀,Xmat,ξ,Λ,Matrix.mul_apply,Fin.sum_univ_two]

#print axioms raw_joint_native_evaluation_and_flow
#print axioms raw_actual_exp_derivative_entry
#print axioms raw_actual_fundamental_derivative_entry
end IndependentHW16NativeAction
