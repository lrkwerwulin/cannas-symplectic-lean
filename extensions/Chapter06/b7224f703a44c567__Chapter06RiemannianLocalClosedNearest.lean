import CannasHarness.Chapter06RiemannianCompactNearest

/-! For a closed subset of an arbitrary Riemannian manifold, a whole
open neighborhood of every point admits an actual global nearest
point. Compactness is local only; every competitive point is forced
into the chosen compact patch, so no completeness is needed. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology
open scoped ContDiff Manifold ENNReal
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

theorem original_distance_double_ball_in_open_neighborhood (G : SmoothRiemannianMetric E M) {p : M}
    {U : Set M} (hU : IsOpen U) (hp : p ∈ U) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d < (⊤ : ℝ≥0∞) ∧
      ∀ {x y : M}, originalPiecewiseEDist G p y < d →
        originalPiecewiseEDist G x y ≤ originalPiecewiseEDist G p y → x ∈ U := by
  obtain ⟨a,ha,hUa⟩ := (originalPiecewiseEDist_nhds_basis G p).mem_iff.1 (hU.mem_nhds hp)
  obtain ⟨r,_,hr,hrA⟩ := ENNReal.lt_iff_exists_real_btwn.1 ha
  have hR : 0 < r := ENNReal.ofReal_pos.1 hr
  let d := ENNReal.ofReal (r / 3)
  have hS : 0 < r / 3 := by positivity
  have hdA : d + d < a := by
    change ENNReal.ofReal (r / 3) + ENNReal.ofReal (r / 3) < a
    rw [← ENNReal.ofReal_add hS.le hS.le]
    exact ((ENNReal.ofReal_lt_ofReal_iff hR).2 (by linarith)).trans hrA
  refine ⟨d,ENNReal.ofReal_pos.2 hS,ENNReal.ofReal_lt_top,?_⟩
  intro x y hy hx
  apply hUa
  refine ((originalPiecewiseEDist_triangle G p y x).trans_lt ?_).trans hdA
  have hx' : originalPiecewiseEDist G y x < d :=
    (originalPiecewiseEDist_comm G y x).trans_lt (hx.trans_lt hy)
  exact ENNReal.add_lt_add hy hx'

theorem closed_subset_local_global_nearest (G : SmoothRiemannianMetric E M)
    {S U K : Set M} (hS : IsClosed S) (hU : IsOpen U) (hK : IsCompact K)
    (hUK : S ∩ U ⊆ K) {p : M} (hps : p ∈ S) (hpu : p ∈ U) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d < (⊤ : ℝ≥0∞) ∧
      ∀ y : M, originalPiecewiseEDist G p y < d →
      (∃ q ∈ S ∩ U, originalPiecewiseEDist G q y = originalEDistanceTo G S y) ∧
      (∀ q : M, originalPiecewiseEDist G q y ≤ originalPiecewiseEDist G p y → q ∈ U) := by
  obtain ⟨d,hd,hdf,hLocal⟩ := original_distance_double_ball_in_open_neighborhood G hU hpu
  have hpK : p ∈ K ∩ S := ⟨hUK ⟨hps,hpu⟩,hps⟩
  have hC : IsCompact (K ∩ S) := hK.inter_right hS
  refine ⟨d,hd,hdf,?_⟩
  intro y hy
  obtain ⟨q,hq,_,hNear⟩ := original_compact_nearest_point G hC ⟨p,hpK⟩ y
  have hpNear := hNear p hpK
  have hAll (x : M) (hx : x ∈ S) :
      originalPiecewiseEDist G q y ≤ originalPiecewiseEDist G x y := by
    by_cases hh : originalPiecewiseEDist G x y ≤ originalPiecewiseEDist G p y
    · exact hNear x ⟨hUK ⟨hx,hLocal hy hh⟩,hx⟩
    · exact hpNear.trans (lt_of_not_ge hh).le
  refine ⟨⟨q,⟨hq.2,hLocal hy hpNear⟩,?_⟩,fun _ hx => hLocal hy hx⟩
  exact le_antisymm (le_iInf fun x : S => hAll x x.prop)
    (iInf_le (fun x : S => originalPiecewiseEDist G (x : M) y) ⟨q,hq.2⟩)

theorem closed_subset_has_attaining_open_neighborhood (G : SmoothRiemannianMetric E M)
    {S : Set M} (hS : IsClosed S) :
    ∃ U : Set M, IsOpen U ∧ S ⊆ U ∧ ∀ y ∈ U,
      ∃ q ∈ S, originalPiecewiseEDist G q y = originalEDistanceTo G S y := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace E M
  have hP (p : S) : ∃ d : ℝ≥0∞, 0 < d ∧ ∀ y : M, originalPiecewiseEDist G p.val y < d →
      ∃ q ∈ S, originalPiecewiseEDist G q y = originalEDistanceTo G S y := by
    obtain ⟨K,hK,hpK,_⟩ := exists_compact_subset isOpen_univ (mem_univ p.val)
    obtain ⟨d,hd,_,hD⟩ := closed_subset_local_global_nearest G hS isOpen_interior hK
      (fun _ hx => interior_subset hx.2) p.prop hpK
    refine ⟨d,hd,?_⟩
    intro y hy
    obtain ⟨q,hq,hqD⟩ := (hD y hy).1
    exact ⟨q,hq.1,hqD⟩
  choose d hd hP' using hP
  let V (p : S) : Set M := {y | originalPiecewiseEDist G p.val y < d p}
  refine ⟨⋃ p, V p,isOpen_iUnion fun p => isOpen_Iio.preimage
    ((originalPiecewiseEDist_continuous G).comp (continuous_const.prodMk continuous_id)),?_,?_⟩
  · intro x hx
    exact mem_iUnion.2 ⟨⟨x,hx⟩,by simpa only [V,mem_setOf_eq,originalPiecewiseEDist_self] using hd ⟨x,hx⟩⟩
  · intro y hy
    obtain ⟨p,hpy⟩ := mem_iUnion.mp hy
    exact hP' p y hpy

#print axioms original_distance_double_ball_in_open_neighborhood
#print axioms closed_subset_local_global_nearest
#print axioms closed_subset_has_attaining_open_neighborhood
end CannasHarness.Smooth.Ch06RiemannianCoordinates
