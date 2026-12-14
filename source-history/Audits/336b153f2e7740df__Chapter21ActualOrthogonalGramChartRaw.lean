import CannasHarness.Chapter21ActualOrthogonalGramChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Topology Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff

namespace CannasHarness.RAW.Chapter21ActualOrthogonalGramChart

open CannasHarness.Chapter21ActualOrthogonalGramChart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "O" => Matrix.orthogonalGroup ι ℝ
local notation "K" => GramSkew (ι := ι)

theorem raw_native_orientation_reversing_orthogonal_chart (Q : O) (hQ : Q.val.det = -1) :
    ∃ (e : OpenPartialHomeomorph O K) (L : K →L[ℝ] M),
      Q ∈ e.source ∧ e Q = 0 ∧ (0 : K) ∈ e.target ∧ e.symm 0 = Q ∧
      (∀ A : O, A ∈ e.source → A.val.det = -1) ∧
      (∀ X : K, L X = Q.val * X.val) ∧
      ContDiffOn ℝ ∞ (fun X : K => (e.symm X).val) e.target ∧
      HasFDerivAt (fun X : K => (e.symm X).val) L 0 := by
  obtain ⟨hs,hz⟩ := actualOrthogonalGramChart_at_center Q
  obtain ⟨ht,hi⟩ := actualOrthogonalGramChart_inverse_at_zero Q
  refine ⟨actualOrthogonalGramChart Q,orthogonalGramTangent Q,hs,hz,ht,hi,?_,
    orthogonalGramTangent_eval Q,actualOrthogonalGramChart_inverse_smooth Q,
    actualOrthogonalGramChart_inverse_hasFDerivAt_zero Q⟩
  intro A hA
  exact (actualOrthogonalGramChart_source_same_det Q A hA).trans hQ

#print axioms raw_native_orientation_reversing_orthogonal_chart

end CannasHarness.RAW.Chapter21ActualOrthogonalGramChart
