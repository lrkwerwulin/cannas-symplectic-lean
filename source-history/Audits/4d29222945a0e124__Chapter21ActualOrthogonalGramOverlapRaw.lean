import CannasHarness.Chapter21ActualOrthogonalGramOverlap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Topology Matrix
open scoped Matrix Matrix.Norms.Operator ContDiff

namespace CannasHarness.RAW.Chapter21ActualOrthogonalGramOverlap

open CannasHarness.Chapter21ActualOrthogonalGramChart
open CannasHarness.Chapter21ActualOrthogonalGramOverlap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "O" => Matrix.orthogonalGroup ι ℝ
local notation "K" => GramSkew (ι := ι)
local notation "e" => actualOrthogonalGramChart

theorem raw_negative_orthogonal_gram_overlap (Q R : O) (hQ : Q.val.det = -1)
    (hQR : Q ∈ (e R).source) :
    let t := (e Q).symm.trans (e R)
    (0 : K) ∈ t.source ∧ t 0 = e R Q ∧ R.val.det = -1 ∧
    ContDiffOn ℝ ∞ t t.source ∧ ContDiffOn ℝ ∞ t.symm t.target ∧
    (∀ X : K, X ∈ t.source →
      (e R).symm (t X) = (e Q).symm X ∧ ((e Q).symm X).val.det = -1) ∧
    ∃ L : K →L[ℝ] K, HasFDerivAt t L 0 ∧
      ∀ X : K, L X = fderiv ℝ (gramChartForwardExtension R) Q.val (Q.val * X.val) := by
  let t := actualOrthogonalGramTransition Q R
  change (0 : K) ∈ t.source ∧ t 0 = e R Q ∧ R.val.det = -1 ∧
    ContDiffOn ℝ ∞ t t.source ∧ ContDiffOn ℝ ∞ t.symm t.target ∧ _ ∧ _
  obtain ⟨h0,ht0⟩ := actualOrthogonalGramTransition_at_center Q R hQR
  have hR : R.val.det = -1 := (actualOrthogonalGramChart_source_same_det R Q hQR).symm.trans hQ
  refine ⟨h0,ht0,hR,actualOrthogonalGramTransition_smooth Q R,
    actualOrthogonalGramTransition_symm_smooth Q R,?_,?_⟩
  · intro X hX
    exact ⟨actualOrthogonalGramTransition_representative Q R hX,
      (actualOrthogonalGramTransition_same_det Q R hX).1.trans hQ⟩
  · exact ⟨gramTransitionCenterDerivative Q R,
      (actualOrthogonalGramTransition_hasFDerivAt_center Q R hQR).2,
      gramTransitionCenterDerivative_eval Q R⟩

theorem raw_opposite_orthogonal_charts_no_overlap (Q R : O)
    (h : Q.val.det ≠ R.val.det) :
    ((e Q).symm.trans (e R)).source = ∅ ∧ ((e Q).symm.trans (e R)).target = ∅ :=
  ⟨actualOrthogonalGramTransition_different_det_source_empty Q R h,
    actualOrthogonalGramTransition_different_det_target_empty Q R h⟩

#print axioms raw_negative_orthogonal_gram_overlap
#print axioms raw_opposite_orthogonal_charts_no_overlap

end CannasHarness.RAW.Chapter21ActualOrthogonalGramOverlap
