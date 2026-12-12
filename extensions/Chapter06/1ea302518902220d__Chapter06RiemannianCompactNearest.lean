import CannasHarness.Chapter06RiemannianGlobalDistance
import CannasHarness.Chapter06RiemannianDistanceNeighborhood
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! The actual path distance induces the original manifold topology
and attains its distance to every nonempty compact set. The result is
global; neither completeness nor a supplied closest point is used. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle MeasureTheory
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem originalPiecewiseEDist_nhds_basis (G : SmoothRiemannianMetric E M) (p : M) :
    (𝓝 p).HasBasis (fun ε : ℝ≥0∞ => 0 < ε)
      (fun ε => {y : M | originalPiecewiseEDist G p y < ε}) := by
  obtain ⟨A⟩ := exists_actualChartSprayGerm G p
  obtain ⟨B⟩ := exists_actualNormalBall G p A
  refine Filter.hasBasis_iff.2 (fun U => ⟨?_,?_⟩)
  · intro hU
    obtain ⟨r,hr,_,hSub⟩ := B.small_distance_ball_refines hU
    exact ⟨ENNReal.ofReal r,ENNReal.ofReal_pos.2 hr,hSub⟩
  · rintro ⟨ε,hε,hSub⟩
    obtain ⟨r,_,hr,hrε⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
    let s := min r B.barrier
    have hs : 0 < s := lt_min (ENNReal.ofReal_pos.1 hr) B.barrier_pos
    have hOpen := B.small_distance_ball_open hs (min_le_right r B.barrier)
    have h0 : p ∈ {y : M | originalPiecewiseEDist G p y < ENNReal.ofReal s} := by
      change originalPiecewiseEDist G p p < ENNReal.ofReal s
      simpa only [originalPiecewiseEDist_self] using ENNReal.ofReal_pos.2 hs
    apply mem_of_superset (hOpen.mem_nhds h0)
    intro y hy
    exact hSub (hy.trans ((ENNReal.ofReal_le_ofReal (min_le_left r B.barrier)).trans_lt hrε))

/-- No new topology is installed: the construction is definitionally
compatible with the manifold's original topology. -/
noncomputable abbrev originalRiemannianPseudoEMetric (G : SmoothRiemannianMetric E M) :
    PseudoEMetricSpace M :=
  PseudoEMetricSpace.ofEDistOfTopology (originalPiecewiseEDist G)
    (originalPiecewiseEDist_self G) (originalPiecewiseEDist_comm G)
    (originalPiecewiseEDist_triangle G) (originalPiecewiseEDist_nhds_basis G)

noncomputable abbrev originalRiemannianEMetric (G : SmoothRiemannianMetric E M) : EMetricSpace M := by
  letI : PseudoEMetricSpace M := originalRiemannianPseudoEMetric G
  exact EMetricSpace.ofT0PseudoEMetricSpace M

theorem originalPiecewiseEDist_continuous (G : SmoothRiemannianMetric E M) :
    Continuous (fun z : M × M => originalPiecewiseEDist G z.1 z.2) := by
  letI : PseudoEMetricSpace M := originalRiemannianPseudoEMetric G
  exact continuous_edist

theorem originalPiecewiseEDist_eq_zero_iff (G : SmoothRiemannianMetric E M) {x y : M} :
    originalPiecewiseEDist G x y = 0 ↔ x = y := by
  letI : EMetricSpace M := originalRiemannianEMetric G
  change edist x y = 0 ↔ x = y
  exact edist_eq_zero

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Literal extended-distance infimum over members of a set. -/
def originalEDistanceTo (G : SmoothRiemannianMetric E M) (X : Set M) (y : M) : ℝ≥0∞ :=
  ⨅ x : X, originalPiecewiseEDist G (x:M) y

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem originalEDistanceTo_le_add (G : SmoothRiemannianMetric E M) (X : Set M) (x y : M) :
    originalEDistanceTo G X x ≤ originalEDistanceTo G X y + originalPiecewiseEDist G x y := by
  unfold originalEDistanceTo
  rw [ENNReal.iInf_add]
  apply le_iInf
  intro z
  have hT := originalPiecewiseEDist_triangle G (z:M) y x
  rw [originalPiecewiseEDist_comm G y x] at hT
  exact (iInf_le (fun u : X => originalPiecewiseEDist G (u:M) x) z).trans hT

theorem originalEDistanceTo_continuous (G : SmoothRiemannianMetric E M) (X : Set M) :
    Continuous (originalEDistanceTo G X) := by
  letI : PseudoEMetricSpace M := originalRiemannianPseudoEMetric G
  apply continuous_of_le_add_edist 1 (by simp)
  intro x y
  rw [one_mul]
  exact originalEDistanceTo_le_add G X x y

/-- The actual extended-distance tubular carrier is open, in the
original manifold topology, for every positive radius. -/
theorem original_distance_neighborhood_open (G : SmoothRiemannianMetric E M) (X : Set M) (r : ℝ≥0∞) :
    IsOpen {y : M | originalEDistanceTo G X y < r} :=
  isOpen_Iio.preimage (originalEDistanceTo_continuous G X)

/-- Every nonempty compact set has an actual nearest point for the
original distance, including the extended-distance convention if the
given point is in a different path component. -/
theorem original_compact_nearest_point (G : SmoothRiemannianMetric E M) {X : Set M}
    (hX : IsCompact X) (hNE : X.Nonempty) (y : M) :
    ∃ x ∈ X, originalPiecewiseEDist G x y = originalEDistanceTo G X y ∧
      ∀ z ∈ X, originalPiecewiseEDist G x y ≤ originalPiecewiseEDist G z y := by
  have hC : Continuous (fun x : M => originalPiecewiseEDist G x y) :=
    (originalPiecewiseEDist_continuous G).comp (continuous_id.prodMk continuous_const)
  obtain ⟨x,hx,hMin⟩ := hX.exists_isMinOn hNE hC.continuousOn
  refine ⟨x,hx,?_,fun z hz => hMin hz⟩
  apply le_antisymm
  · apply le_iInf
    intro z
    exact hMin z.prop
  · exact iInf_le (fun z : X => originalPiecewiseEDist G (z:M) y) ⟨x,hx⟩

/-- A point in the actual epsilon-neighborhood has a finite-distance
nearest member of the compact set, without a nonemptiness premise. -/
theorem original_nearest_in_distance_neighborhood (G : SmoothRiemannianMetric E M)
    {X : Set M} (hX : IsCompact X) {y : M} {r : ℝ≥0∞}
    (hy : originalEDistanceTo G X y < r) :
    ∃ x ∈ X, originalPiecewiseEDist G x y = originalEDistanceTo G X y ∧
      originalPiecewiseEDist G x y < r := by
  have hNE : X.Nonempty := by
    by_contra hn
    have hz : X = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    rw [hz] at hy
    have hTop : originalEDistanceTo G (∅ : Set M) y = ⊤ := by
      unfold originalEDistanceTo
      exact iInf_eq_top.2 (fun z => False.elim z.prop)
    rw [hTop] at hy
    exact (not_top_lt hy)
  obtain ⟨x,hx,hEq,_⟩ := original_compact_nearest_point G hX hNE y
  exact ⟨x,hx,hEq,hEq.trans_lt hy⟩

#print axioms originalPiecewiseEDist_nhds_basis
#print axioms originalPiecewiseEDist_continuous
#print axioms originalEDistanceTo_continuous
#print axioms original_compact_nearest_point
#print axioms original_nearest_in_distance_neighborhood
end CannasHarness.Smooth.Ch06RiemannianCoordinates
