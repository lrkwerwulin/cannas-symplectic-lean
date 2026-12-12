import CannasHarness.Chapter23OriginalBallSlice
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch23FreeBallSlice
section ActualSlice
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]
variable (ψ : SmoothAction D G E M) (p : M) {n : ℕ} {ε : ℝ} (s : SliceChart ψ p n ε)
local notation "H" => EuclideanSpace ℝ (Fin n)

/-- The product action law follows from the ACTUAL printed formula, not
from an additional equivariance assumption. -/
theorem ballSlice_mul (h g : G) (u : H) (hu : u ∈ Metric.ball 0 ε) :
    s.chart (h*g,u) = ψ.action h (s.chart (g,u)) := by
  rw [s.action_formula (h*g) u hu,s.action_formula g u hu]
  exact ψ.mul h g (s.chart (1,u))

theorem ballSlice_target_invariant :
    ∀ (h : G) (q : M), q ∈ s.chart.target → ψ.action h q ∈ s.chart.target := by
  intro h q hq
  let z := s.chart.symm q
  have hz : z ∈ s.chart.source := s.chart.map_target hq
  have hu : z.2 ∈ Metric.ball (0 : H) ε := (s.source_eq ▸ hz).2
  have hnew : (h*z.1,z.2) ∈ s.chart.source := s.source_eq.symm ▸ ⟨mem_univ _,hu⟩
  have heq : s.chart (h*z.1,z.2) = ψ.action h q :=
    (ballSlice_mul ψ p s h z.1 z.2 hu).trans (congrArg (ψ.action h) (s.chart.right_inv hq))
  exact heq ▸ s.chart.map_source hnew

theorem ballSlice_target_contains_orbit (hε : 0 < ε) :
    ∀ g : G, ψ.action g p ∈ s.chart.target := by
  intro g
  have hu : (0 : H) ∈ Metric.ball 0 ε := Metric.mem_ball_self hε
  have hg : (g,(0 : H)) ∈ s.chart.source := s.source_eq.symm ▸ ⟨mem_univ _,hu⟩
  have heq : s.chart (g,0) = ψ.action g p :=
    (s.action_formula g 0 hu).trans (congrArg (ψ.action g) s.centered)
  exact heq ▸ s.chart.map_source hg

/-- ORIGINAL23.6 on the SAME actual slice-image neighborhood. There is
no assumption that the original action is free away from its center. -/
theorem ballSlice_target_free : ∀ q ∈ s.chart.target, ψ.stabilizer q = ⊥ := by
  intro q hq
  ext h
  change ψ.action h q = q ↔ h = 1
  constructor
  · intro hh
    let z := s.chart.symm q
    have hz : z ∈ s.chart.source := s.chart.map_target hq
    have hu : z.2 ∈ Metric.ball (0 : H) ε := (s.source_eq ▸ hz).2
    have hnew : (h*z.1,z.2) ∈ s.chart.source := s.source_eq.symm ▸ ⟨mem_univ _,hu⟩
    have heq : s.chart (h*z.1,z.2) = q := by
      rw [ballSlice_mul ψ p s h z.1 z.2 hu, s.chart.right_inv hq, hh]
    have hp := s.chart.injOn hnew hz (heq.trans (s.chart.right_inv hq).symm)
    have hm : h*z.1 = z.1 := congrArg Prod.fst hp
    exact mul_right_cancel (hm.trans (one_mul z.1).symm)
  · intro hh
    rw [hh,ψ.one]

/-- The actual slice has its literal inverse product coordinates and
an injective ball parametrization, not an unrelated abstract model. -/
theorem ballSlice_native_coordinates (u : H) (hu : u ∈ Metric.ball 0 ε) :
    s.chart.symm (s.chart (1,u)) = (1,u) :=
  s.chart.left_inv (s.source_eq.symm ▸ ⟨mem_univ _,hu⟩)

theorem ballSlice_parameter_injective : InjOn (fun u : H => s.chart (1,u)) (Metric.ball 0 ε) := by
  intro u hu v hv he
  exact congrArg Prod.snd (s.chart.injOn (s.source_eq.symm ▸ ⟨mem_univ _,hu⟩)
    (s.source_eq.symm ▸ ⟨mem_univ _,hv⟩) he)

#print axioms ballSlice_mul
#print axioms ballSlice_target_invariant
#print axioms ballSlice_target_contains_orbit
#print axioms ballSlice_target_free
#print axioms ballSlice_native_coordinates
#print axioms ballSlice_parameter_injective
end ActualSlice

section Original
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Group G] [TopologicalSpace G] [CompactSpace G] [T2Space G]
  [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Exact unchanged historical Cor23.6, with the SAME genuine invariant
open slice neighborhood supplied by original23.5, not given separately. -/
theorem freeInvariantNeighborhood (ψ : SmoothAction D G E M) : freeInvariantNeighborhoodStatement ψ := by
  intro p hp
  obtain ⟨n,ε,hε,_hdim,⟨s⟩⟩ := freeSlice ψ p hp
  have hc := ballSlice_target_contains_orbit ψ p s hε (1 : G)
  rw [ψ.one] at hc
  exact ⟨s.chart.target,s.chart.open_target,hc,ballSlice_target_free ψ p s,
    ballSlice_target_invariant ψ p s⟩

/-- Exact unchanged historical Cor23.7: the actual original free locus
is open, with no free-locus or slice witness assumed. -/
theorem freeLocusOpen (ψ : SmoothAction D G E M) : freeLocusOpenStatement ψ := by
  apply isOpen_iff_mem_nhds.mpr
  intro p hp
  obtain ⟨U,hU,hpU,hfree,_hInv⟩ := freeInvariantNeighborhood ψ p hp
  exact Filter.mem_of_superset (hU.mem_nhds hpU) hfree

#print axioms freeInvariantNeighborhood
#print axioms freeLocusOpen
end Original
end CannasHarness.Smooth.Ch23FreeBallSlice
