import CannasHarness.Chapter22ActualSO3GramAtlas

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff Manifold Topology
namespace CannasHarness.RAW.Chapter22ActualSO3GramAtlas

open CannasHarness.Chapter22ActualSO3GramIdentityChart
  CannasHarness.Chapter22ActualSO3GramAtlas

attribute [local instance] actualSO3GramChartedSpace

private def rawDiag : Fin 3 → ℝ := ![-1,-1,1]

private def rawHalfTurn : SO3 := ⟨Matrix.diagonal rawDiag,by
  rw [Matrix.mem_specialOrthogonalGroup_iff,Matrix.mem_orthogonalGroup_iff']
  constructor
  · rw [Matrix.diagonal_transpose,Matrix.diagonal_mul_diagonal]
    have he : (fun i ↦ rawDiag i * rawDiag i) = fun _ ↦ (1:ℝ) := by
      funext i
      fin_cases i <;> norm_num [rawDiag]
    rw [he,Matrix.diagonal_one]
  · rw [Matrix.det_diagonal]
    norm_num [rawDiag,Fin.prod_univ_succ]⟩

/-- A literal nonidentity real half-turn has its own genuine preferred
chart, with actual inverse at the zero of the skew model. -/
theorem raw_nonidentity_rotation_chart :
    rawHalfTurn.val 0 0 = -1 ∧
      rawHalfTurn ∈ (chartAt Skew rawHalfTurn).source ∧
      chartAt Skew rawHalfTurn rawHalfTurn = 0 ∧
      (chartAt Skew rawHalfTurn).symm (0:Skew) = rawHalfTurn := by
  refine ⟨by simp [rawHalfTurn,rawDiag],(translatedGramChart_center rawHalfTurn).1,
    (translatedGramChart_center rawHalfTurn).2,?_⟩
  rw [actualSO3Gram_chartAt,translatedGramChart_symm_apply,
    actualSO3IdentityGramChart_inverse_at_zero.2,mul_one]

#print axioms raw_nonidentity_rotation_chart
end CannasHarness.RAW.Chapter22ActualSO3GramAtlas
