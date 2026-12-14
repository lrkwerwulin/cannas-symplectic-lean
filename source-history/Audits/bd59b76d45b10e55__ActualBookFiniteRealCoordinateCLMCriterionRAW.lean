import CannasHarness.Chapter30ActualFiniteRealCoordinateCLMCriterion

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 200000
set_option maxRecDepth 2048
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

noncomputable section
namespace Cannas.ActualBookNearbyFree
open Function
open scoped BigOperators

namespace RealCoordinateCLMCriterionAudit

local notation "Y" => (Fin 2 → ℝ)

private def D : ℝ →L[ℝ] Y :=
  ContinuousLinearMap.toSpanSingleton ℝ (![1,2] : Y)

private def n : Y := ![(2:ℝ),-1]

/-- A literal rank-two proper range is detected by the actual
nonzero signed coefficient vector (2,-1), not by either one of
the two coordinate functionals separately. -/
theorem audit_rank_two_line_signed_annihilator :
    n ≠ 0 ∧ (∀ t : ℝ, (∑ i, n i * D t i) = 0) ∧ ¬ Surjective D := by
  have hn : n ≠ 0 := by
    intro h
    have hh := congrFun h (0:Fin 2)
    change (2:ℝ) = 0 at hh
    exact two_ne_zero hh
  have hz (t : ℝ) : (∑ i, n i * D t i) = 0 := by
    rw [Fin.sum_univ_two]
    change (2:ℝ)*(t*1)+(-1)*(t*2)=0
    ring
  refine ⟨hn,hz,?_⟩
  intro h
  obtain ⟨t,ht⟩ := (book_clm_real_coordinates_surjective_iff_scalar_onto D).mp h n hn (1:ℝ)
  exact zero_ne_one ((hz t).symm.trans ht)

end RealCoordinateCLMCriterionAudit

#print axioms book_real_coordinate_linear_functional_apply
#print axioms book_clm_real_coordinates_surjective_iff_scalar_onto
#print axioms RealCoordinateCLMCriterionAudit.audit_rank_two_line_signed_annihilator

end Cannas.ActualBookNearbyFree
