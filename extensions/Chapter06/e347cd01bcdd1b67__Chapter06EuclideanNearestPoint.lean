import CannasHarness.Chapter06EuclideanUniformNormalTube
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch06EuclideanNearestPoint
open Ch06EuclideanNormalGeometry Ch06EuclideanUniformNormalTube Ch09GeneralNormalAtlas
variable {E F N : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
  [IsManifold 𝓘(ℝ,F) ∞ N]
local notation "IE" => 𝓘(ℝ,E)

/-- The ORIGINAL distance neighborhood, not the image of an arbitrary tube. -/
def distanceNeighborhood (S : ClosedSubmanifold F N E E) (ε : ℝ) : Set E :=
  {p | ∃ q : N, dist p (S.inclusion q) < ε}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
theorem distanceNeighborhood_open (S : ClosedSubmanifold F N E E) (ε : ℝ) :
    IsOpen (distanceNeighborhood S ε) := by
  have he : distanceNeighborhood S ε = ⋃ q : N, {p : E | dist p (S.inclusion q) < ε} := by
    ext p
    simp only [distanceNeighborhood,mem_setOf_eq,mem_iUnion]
  rw [he]
  exact isOpen_iUnion (fun q => isOpen_lt (continuous_id.dist continuous_const) continuous_const)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- The actual distance to the original compact submanifold ATTAINS its
minimum; an attained minimum is not passed in as a witness. -/
theorem exists_distance_minimizer [CompactSpace N] [Nonempty N]
    (S : ClosedSubmanifold F N E E) (p : E) :
    ∃ q : N, ∀ r : N, dist p (S.inclusion q) ≤ dist p (S.inclusion r) := by
  obtain ⟨q,_,hq⟩ := isCompact_univ.exists_isMinOn
    (s := (univ : Set N)) univ_nonempty
      (continuous_const.dist S.closedEmbedding.1.1.continuous).continuousOn
  exact ⟨q,fun r => hq (mem_univ r)⟩

section ActualTube
variable [CompactSpace N] [Nonempty N] (S : ClosedSubmanifold F N E E)
local instance : ChartedSpace E (OrthogonalNormalBundle S euclideanMetric) := nativeAtlas S euclideanMetric
local instance : IsManifold IE ∞ (OrthogonalNormalBundle S euclideanMetric) := native_manifold S euclideanMetric

/-- TRUE equality of the image of the actual normal epsilon ball with
the original epsilon distance neighborhood, proved with Fermat and
compact attainment. In particular no image-equality hypothesis is used. -/
theorem normal_exp_target_eq (ε : ℝ) (e : PartialDiffeomorph IE IE (OrthogonalNormalBundle S euclideanMetric) E ∞)
    (hs : e.source = normalBall S ε) (he : ∀ n, e n = normalExp S n) : e.target = distanceNeighborhood S ε := by
  ext p
  constructor
  · intro hp
    let n := e.symm p
    have hn : n ∈ e.source := e.toOpenPartialHomeomorph.map_target hp
    have hnorm : ‖(show E from n.1.2.snd)‖ < ε := by
      change n ∈ normalBall S ε
      rw [← hs]
      exact hn
    have hpExp : normalExp S n = p := (he n).symm.trans (e.toOpenPartialHomeomorph.right_inv hp)
    refine ⟨n.1.1,?_⟩
    rw [← hpExp]
    simpa only [normalExp,dist_eq_norm,add_sub_cancel_left] using hnorm
  · rintro ⟨r,hr⟩
    obtain ⟨q,hq⟩ := exists_distance_minimizer S p
    let v : orthogonalNormalFiber S euclideanMetric q := ⟨p-S.inclusion q,minimizer_normal S p q hq⟩
    let n : OrthogonalNormalBundle S euclideanMetric := orthogonalNormalPoint q v
    have hn : n ∈ e.source := by
      rw [hs]
      change ‖p-S.inclusion q‖ < ε
      simpa only [dist_eq_norm] using (hq r).trans_lt hr
    have hpExp : e n = p := by rw [he]; change S.inclusion q + (p-S.inclusion q) = p; abel
    exact hpExp ▸ e.toOpenPartialHomeomorph.map_source hn

/-- Every genuine distance minimizer is the base of the ACTUAL inverse
normal-exp chart. Uniqueness is proved by actual injection and the
proved normal condition, not stipulated as a projection property. -/
theorem minimizer_eq_inverse_base (ε : ℝ) (e : PartialDiffeomorph IE IE (OrthogonalNormalBundle S euclideanMetric) E ∞)
    (hs : e.source = normalBall S ε) (he : ∀ n, e n = normalExp S n) (p : E) (hp : p ∈ e.target) (q : N)
    (hq : ∀ r : N, dist p (S.inclusion q) ≤ dist p (S.inclusion r)) : q = (e.symm p).1.1 := by
  obtain ⟨r,hr⟩ := (normal_exp_target_eq S ε e hs he ▸ hp)
  let v : orthogonalNormalFiber S euclideanMetric q := ⟨p-S.inclusion q,minimizer_normal S p q hq⟩
  let n : OrthogonalNormalBundle S euclideanMetric := orthogonalNormalPoint q v
  have hn : n ∈ e.source := by
    rw [hs]
    change ‖p-S.inclusion q‖ < ε
    simpa only [dist_eq_norm] using (hq r).trans_lt hr
  have hnp : e n = p := by rw [he]; change S.inclusion q + (p-S.inclusion q) = p; abel
  have hi : n = e.symm p := e.toOpenPartialHomeomorph.injOn hn
    (e.toOpenPartialHomeomorph.map_target hp) (hnp.trans (e.toOpenPartialHomeomorph.right_inv hp).symm)
  exact congrArg (fun z : OrthogonalNormalBundle S euclideanMetric => z.1.1) hi

/-- The literal nearest-point equivalence, with the minimizing direction
also established by actual compact attainment. -/
theorem minimizer_iff_inverse_base (ε : ℝ) (e : PartialDiffeomorph IE IE (OrthogonalNormalBundle S euclideanMetric) E ∞)
    (hs : e.source = normalBall S ε) (he : ∀ n, e n = normalExp S n) (p : E) (hp : p ∈ e.target) (q : N) :
    (∀ r : N, dist p (S.inclusion q) ≤ dist p (S.inclusion r)) ↔ q = (e.symm p).1.1 := by
  constructor
  · exact minimizer_eq_inverse_base S ε e hs he p hp q
  · intro hq
    obtain ⟨r,hr⟩ := exists_distance_minimizer S p
    have heq := minimizer_eq_inverse_base S ε e hs he p hp r hr
    have hrq : r = q := heq.trans hq.symm
    exact hrq ▸ hr

end ActualTube
#print axioms distanceNeighborhood_open
#print axioms exists_distance_minimizer
#print axioms normal_exp_target_eq
#print axioms minimizer_eq_inverse_base
#print axioms minimizer_iff_inverse_base
end CannasHarness.Smooth.Ch06EuclideanNearestPoint
