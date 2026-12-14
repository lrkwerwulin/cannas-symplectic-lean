import CannasHarness.Chapter21ActualOrthogonalGramChart
import Mathlib.Topology.OpenPartialHomeomorph.Composition
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
Cannas da Silva §21.2, PDF136 printed p.128 b003. The actual Gram
charts on the original full real orthogonal matrix group are smoothly
compatible on their literal overlaps, including the negative sheet.
This file proves the actual chart changes, not a global LieGroup.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

noncomputable section
open Set Matrix Topology
open scoped Matrix Matrix.Norms.Operator ContDiff

namespace CannasHarness.Chapter21ActualOrthogonalGramOverlap
open CannasHarness.Chapter21ActualOrthogonalGramChart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "O" => Matrix.orthogonalGroup ι ℝ
local notation "K" => GramSkew (ι := ι)
local notation "e" => actualOrthogonalGramChart

/-- The actual transition on the original orthogonal carrier;
composition is taken with the precise partial-homeomorphism domain. -/
def actualOrthogonalGramTransition (Q R : O) : OpenPartialHomeomorph K K :=
  (e Q).symm.trans (e R)

theorem actualOrthogonalGramTransition_source (Q R : O) :
    (actualOrthogonalGramTransition Q R).source =
      (e Q).target ∩ (e Q).symm ⁻¹' (e R).source := by
  exact OpenPartialHomeomorph.trans_source (e Q).symm (e R)

theorem actualOrthogonalGramTransition_target (Q R : O) :
    (actualOrthogonalGramTransition Q R).target =
      (e R).target ∩ (e R).symm ⁻¹' (e Q).source := by
  exact OpenPartialHomeomorph.trans_source (e R).symm (e Q)

theorem actualOrthogonalGramTransition_apply (Q R : O) (X : K) :
    actualOrthogonalGramTransition Q R X = e R ((e Q).symm X) :=
  rfl

theorem actualOrthogonalGramTransition_symm (Q R : O) :
    (actualOrthogonalGramTransition Q R).symm = actualOrthogonalGramTransition R Q :=
  rfl

theorem actualOrthogonalGramTransition_representative (Q R : O) {X : K}
    (hX : X ∈ (actualOrthogonalGramTransition Q R).source) :
    (e R).symm (actualOrthogonalGramTransition Q R X) = (e Q).symm X := by
  rw [actualOrthogonalGramTransition_source] at hX
  rw [actualOrthogonalGramTransition_apply]
  exact (e R).left_inv hX.2

/-- This proves smoothness on the full actual overlap, without
postulating a smooth atlas on the original group. -/
theorem actualOrthogonalGramTransition_smooth (Q R : O) :
    ContDiffOn ℝ ∞ (actualOrthogonalGramTransition Q R)
      (actualOrthogonalGramTransition Q R).source := by
  have hm : (actualOrthogonalGramTransition Q R).source ⊆ (e Q).target := by
    rw [actualOrthogonalGramTransition_source]
    exact inter_subset_left
  have h := (gramChartForwardExtension_smooth R).comp_contDiffOn
    ((actualOrthogonalGramChart_inverse_smooth Q).mono hm)
  exact h.congr fun X _ => actualOrthogonalGramChart_forward_extension R ((e Q).symm X)

theorem actualOrthogonalGramTransition_symm_smooth (Q R : O) :
    ContDiffOn ℝ ∞ (actualOrthogonalGramTransition Q R).symm
      (actualOrthogonalGramTransition Q R).target := by
  change ContDiffOn ℝ ∞ (actualOrthogonalGramTransition Q R).symm
    (actualOrthogonalGramTransition Q R).symm.source
  rw [actualOrthogonalGramTransition_symm]
  exact actualOrthogonalGramTransition_smooth R Q

theorem actualOrthogonalGramTransition_same_det (Q R : O) {X : K}
    (hX : X ∈ (actualOrthogonalGramTransition Q R).source) :
    ((e Q).symm X).val.det = Q.val.det ∧ ((e Q).symm X).val.det = R.val.det := by
  rw [actualOrthogonalGramTransition_source] at hX
  exact ⟨actualOrthogonalGramChart_source_same_det Q _ ((e Q).map_target hX.1),
    actualOrthogonalGramChart_source_same_det R _ hX.2⟩

theorem actualOrthogonalGramTransition_different_det_source_empty (Q R : O)
    (h : Q.val.det ≠ R.val.det) : (actualOrthogonalGramTransition Q R).source = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro X hX
  obtain ⟨hQ,hR⟩ := actualOrthogonalGramTransition_same_det Q R hX
  exact h (hQ.symm.trans hR)

theorem actualOrthogonalGramTransition_different_det_target_empty (Q R : O)
    (h : Q.val.det ≠ R.val.det) : (actualOrthogonalGramTransition Q R).target = ∅ := by
  change (actualOrthogonalGramTransition Q R).symm.source = ∅
  rw [actualOrthogonalGramTransition_symm]
  exact actualOrthogonalGramTransition_different_det_source_empty R Q (fun h' => h h'.symm)

/-- If the original Q belongs to R's chart, zero really is in the
transition domain and its image is R's genuine coordinate of Q. -/
theorem actualOrthogonalGramTransition_at_center (Q R : O) (hQR : Q ∈ (e R).source) :
    (0 : K) ∈ (actualOrthogonalGramTransition Q R).source ∧
      actualOrthogonalGramTransition Q R 0 = e R Q := by
  obtain ⟨h0,hQ⟩ := actualOrthogonalGramChart_inverse_at_zero Q
  constructor
  · rw [actualOrthogonalGramTransition_source]
    exact ⟨h0,by change (e Q).symm 0 ∈ (e R).source; rwa [hQ]⟩
  · rw [actualOrthogonalGramTransition_apply,hQ]

/-- In the actual center overlap the derivative is the derivative of
R's fixed ambient extension applied to the literal matrix tangent QX. -/
def gramTransitionCenterDerivative (Q R : O) : K →L[ℝ] K :=
  (fderiv ℝ (gramChartForwardExtension R) Q.val).comp (orthogonalGramTangent Q)

theorem gramTransitionCenterDerivative_eval (Q R : O) (X : K) :
    gramTransitionCenterDerivative Q R X =
      fderiv ℝ (gramChartForwardExtension R) Q.val (Q.val * X.val) := rfl

theorem actualOrthogonalGramTransition_hasFDerivAt_center (Q R : O)
    (hQR : Q ∈ (e R).source) :
    (0 : K) ∈ (actualOrthogonalGramTransition Q R).source ∧
    HasFDerivAt (actualOrthogonalGramTransition Q R)
      (gramTransitionCenterDerivative Q R) 0 := by
  refine ⟨(actualOrthogonalGramTransition_at_center Q R hQR).1,?_⟩
  have hQ := (actualOrthogonalGramChart_inverse_at_zero Q).2
  have hderiv := (gramChartForwardExtension_smooth R).differentiable (by simp) Q.val
  have hExt : HasFDerivAt (gramChartForwardExtension R)
      (fderiv ℝ (gramChartForwardExtension R) Q.val) (((e Q).symm 0).val) := by
    rw [hQ]
    exact hderiv.hasFDerivAt
  have hh := hExt.comp (0 : K) (actualOrthogonalGramChart_inverse_hasFDerivAt_zero Q)
  exact hh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun X =>
    actualOrthogonalGramChart_forward_extension R ((e Q).symm X))

#print axioms actualOrthogonalGramTransition_source
#print axioms actualOrthogonalGramTransition_target
#print axioms actualOrthogonalGramTransition_representative
#print axioms actualOrthogonalGramTransition_smooth
#print axioms actualOrthogonalGramTransition_symm_smooth
#print axioms actualOrthogonalGramTransition_same_det
#print axioms actualOrthogonalGramTransition_different_det_source_empty
#print axioms actualOrthogonalGramTransition_different_det_target_empty
#print axioms actualOrthogonalGramTransition_at_center
#print axioms actualOrthogonalGramTransition_hasFDerivAt_center

end CannasHarness.Chapter21ActualOrthogonalGramOverlap
