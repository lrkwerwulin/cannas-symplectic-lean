import CannasHarness.Chapter28ActualRangeConeVertexFiniteness

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness

theorem raw_actual_only_possible_extreme_in_cone_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P C : Set E) (p : E) (r : ℝ)
    (hScale : ∀ ⦃d : E⦄, d ∈ C → ∀ ⦃t : ℝ⦄, 0 < t → t • d ∈ C)
    (hG : ∀ d ∈ Metric.ball (0 : E) r, (p+d ∈ P ↔ d ∈ C)) :
    ({q ∈ P | ∀ ⦃a⦄, a ∈ P → ∀ ⦃b⦄, b ∈ P → q ∈ openSegment ℝ a b → a = q} ∩
      Metric.ball p r) ⊆ ({p} : Set E) := by
  rintro q ⟨hq,hB⟩
  exact originalRangeExtremePoint_eq_cone_center P C p r hScale hG hq hB

theorem raw_finite_literal_orbit_readout_vertices {G M E : Type*}
    [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x) (hμ : Continuous μ)
    (w : ∀ x : MulAction.orbitRel.Quotient G M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x) :
    ∃ V : Finset E, ∀ q : E, q ∈ V ↔
      (∃ x : M, μ x = q) ∧
        (∀ a b : M, q ∈ openSegment ℝ (μ a) (μ b) → μ a = q) := by
  classical
  have h := originalActualMoment_extremeValues_finite μ hInv hμ w
  refine ⟨h.toFinset,?_⟩
  intro q
  rw [h.mem_toFinset]
  constructor
  · intro hq
    exact ⟨hq.1,fun a b hqAB => hq.2 (mem_range_self a) (mem_range_self b) hqAB⟩
  · rintro ⟨hq,hExt⟩
    refine ⟨hq,?_⟩
    rintro a ⟨x,rfl⟩ b ⟨y,rfl⟩ hAB
    exact hExt x y hAB

theorem raw_actual_vertex_set_is_finite_without_synchrony {X E : Type*}
    [TopologicalSpace X] [CompactSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : X → E) (hf : Continuous f) (charts : ∀ x : X, OriginalOrbitCenteredConeChart f x) :
    ({q ∈ range f | ∀ ⦃a⦄, a ∈ range f → ∀ ⦃b⦄, b ∈ range f →
      q ∈ openSegment ℝ a b → a = q} : Set E).Finite :=
  actualRange_extremePoints_finite_of_allCenteredConeCharts f hf charts

#print axioms raw_actual_only_possible_extreme_in_cone_ball
#print axioms raw_finite_literal_orbit_readout_vertices
#print axioms raw_actual_vertex_set_is_finite_without_synchrony
