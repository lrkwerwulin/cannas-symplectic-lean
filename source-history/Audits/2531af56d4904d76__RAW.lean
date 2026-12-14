import CannasHarness.Chapter22ActualSO3CotangentLift

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Matrix
open scoped Matrix Manifold ContDiff
namespace CannasHarness.RAW.Chapter22ActualSO3CotangentLift
open CannasHarness.Chapter22ActualSO3CotangentLift

def quarterTurnMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  fun i j ↦ if i = 1 ∧ j = 0 then 1 else
    if i = 0 ∧ j = 1 then -1 else if i = 2 ∧ j = 2 then 1 else 0

private theorem zero_ne_two : (0 : Fin 3) ≠ 2 := by decide
private theorem two_ne_zero : (2 : Fin 3) ≠ 0 := by decide
private theorem one_ne_two : (1 : Fin 3) ≠ 2 := by decide
private theorem two_ne_one : (2 : Fin 3) ≠ 1 := by decide
private theorem fin_three_two (h : 2 < 3) : (⟨2,h⟩ : Fin 3) = 2 := rfl

def quarterTurn : SO3 := ⟨quarterTurnMatrix,by
  rw [Matrix.mem_specialOrthogonalGroup_iff,Matrix.mem_orthogonalGroup_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [quarterTurnMatrix,Matrix.mul_apply,Fin.sum_univ_three,Matrix.one_apply,
        Matrix.transpose_apply,zero_ne_two,two_ne_zero,one_ne_two,two_ne_one,fin_three_two]
  · norm_num [quarterTurnMatrix,Matrix.det_fin_three,zero_ne_two,two_ne_zero,one_ne_two,two_ne_one,fin_three_two]⟩

private theorem quarterTurn_basis_zero :
    rotationCLM quarterTurn (EuclideanSpace.basisFun (Fin 3) ℝ 0) =
      EuclideanSpace.basisFun (Fin 3) ℝ 1 := by
  rw [rotation_coordinates,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_apply]
  ext i
  fin_cases i <;> norm_num [quarterTurn,quarterTurnMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_three,zero_ne_two,two_ne_zero,one_ne_two,two_ne_one,fin_three_two]

/-- A literal ninety-degree matrix acts on both actual base position
and the Riesz vector of the true covector, and not by inverse rotation
of the momentum vector. -/
theorem raw_quarterTurn_native_lift :
    let e₀ := EuclideanSpace.basisFun (Fin 3) ℝ 0
    let e₁ := EuclideanSpace.basisFun (Fin 3) ℝ 1
    nativeCotangentRotation quarterTurn (phaseRieszPack (e₀,e₀)) = phaseRieszPack (e₁,e₁) := by
  dsimp
  rw [nativeCotangentRotation_Riesz_square,quarterTurn_basis_zero]

theorem raw_quarterTurn_tautological_global :
    nativeTautologicalRotationPullback quarterTurn = nativeTautological :=
  nativeCotangentRotation_preserves_tautological quarterTurn

#print axioms raw_quarterTurn_native_lift
#print axioms raw_quarterTurn_tautological_global
end CannasHarness.RAW.Chapter22ActualSO3CotangentLift
