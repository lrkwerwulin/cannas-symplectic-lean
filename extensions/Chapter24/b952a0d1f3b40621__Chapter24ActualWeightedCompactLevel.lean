import CannasHarness.Chapter24ActualWeightedQuotientTopology
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.MetricSpace.ProperSpace

/-! Cannas da Silva §24.5. Compactness of the actual negative
moment ellipsoid and both original positive-weight orbit quotients. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 245000

noncomputable section
open Set Function Topology
open scoped BigOperators

namespace CannasHarness.Chapter24ActualWeightedCompactLevel

open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24ActualWeightedQuotientTopology

variable {n : ℕ}

theorem actualWeightedMomentValue_continuous (w : Fin n → ℕ) :
    Continuous (momentValue w) := by
  unfold momentValue
  refine continuous_const.mul (continuous_finsetSum _ fun k _ => ?_)
  exact continuous_const.mul ((continuous_apply k).norm.pow 2)

theorem actualWeightedLevel_coordinate_sq_bound (w : Fin n → ℕ) (hw : ∀ k, 0 < w k)
    (ξ : ℝ) (z : WeightedLevel w ξ) (k : Fin n) :
    ‖z.val k‖ ^ 2 ≤ -2 * ξ := by
  have hSum : ∑ i, (w i : ℝ) * ‖z.val i‖ ^ 2 = -2 * ξ := by
    have h := z.property
    change -(1/2 : ℝ) * (∑ i, (w i : ℝ) * ‖z.val i‖ ^ 2) = ξ at h
    linarith
  have hk : (1 : ℝ) ≤ (w k : ℝ) := by exact_mod_cast (show 1 ≤ w k from hw k)
  calc
    ‖z.val k‖ ^ 2 = (1 : ℝ) * ‖z.val k‖ ^ 2 := (one_mul _).symm
    _ ≤ (w k : ℝ) * ‖z.val k‖ ^ 2 := mul_le_mul_of_nonneg_right hk (sq_nonneg _)
    _ ≤ ∑ i, (w i : ℝ) * ‖z.val i‖ ^ 2 :=
      Finset.single_le_sum (f := fun i : Fin n => (w i : ℝ) * ‖z.val i‖ ^ 2)
        (fun i _ => by positivity) (Finset.mem_univ k)
    _ = -2 * ξ := hSum

/-- The actual finite-coordinate sup norm is bounded on the literal
level; no equivariance, effectivity, or quotient compactness assumed. -/
theorem actualWeightedLevel_supNorm_bound (w : Fin n → ℕ) (hw : ∀ k, 0 < w k)
    (ξ : ℝ) (z : WeightedLevel w ξ) :
    ‖z.val‖ ≤ Real.sqrt (-2 * ξ) :=
  (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k =>
    Real.le_sqrt_of_sq_le (actualWeightedLevel_coordinate_sq_bound w hw ξ z k)

theorem actualWeightedLevel_isCompact (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (ξ : ℝ) :
    IsCompact {z : Fin n → ℂ | momentValue w z = ξ} := by
  have hc : IsClosed {z : Fin n → ℂ | momentValue w z = ξ} :=
    isClosed_eq (actualWeightedMomentValue_continuous w) continuous_const
  have hb : IsCompact (Metric.closedBall (0 : Fin n → ℂ) (Real.sqrt (-2 * ξ))) :=
    isCompact_closedBall _ _
  refine hb.of_isClosed_subset hc fun z hz => ?_
  rw [Metric.mem_closedBall,dist_zero_right]
  exact actualWeightedLevel_supNorm_bound w hw ξ ⟨z,hz⟩

theorem actualWeightedLevel_compactSpace (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (ξ : ℝ) :
    CompactSpace (WeightedLevel w ξ) :=
  isCompact_iff_compactSpace.1 (actualWeightedLevel_isCompact w hw ξ)

theorem actualWeightedCircleReduced_compactSpace (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (ξ : ℝ) :
    CompactSpace (CircleReducedQuotient w ξ) := by
  letI : CompactSpace (WeightedLevel w ξ) := actualWeightedLevel_compactSpace w hw ξ
  let h := actualWeightedCircleQuotient_open w ξ
  exact h.surjective.compactSpace h.continuous

theorem actualWeightedProjectiveQuotient_compactSpace (w : Fin n → ℕ) (hw : ∀ k, 0 < w k)
    (ξ : ℝ) (hξ : ξ < 0) : CompactSpace (ComplexProjectiveQuotient w) := by
  letI : CompactSpace (CircleReducedQuotient w ξ) := actualWeightedCircleReduced_compactSpace w hw ξ
  exact (weightedProjectivization_homeomorph_original_circle_reduction w hw ξ hξ).symm.compactSpace

#print axioms actualWeightedMomentValue_continuous
#print axioms actualWeightedLevel_coordinate_sq_bound
#print axioms actualWeightedLevel_supNorm_bound
#print axioms actualWeightedLevel_isCompact
#print axioms actualWeightedLevel_compactSpace
#print axioms actualWeightedCircleReduced_compactSpace
#print axioms actualWeightedProjectiveQuotient_compactSpace

end CannasHarness.Chapter24ActualWeightedCompactLevel
