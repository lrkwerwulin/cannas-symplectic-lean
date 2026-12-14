import CannasHarness.Chapter28ActualOriginalMomentFiniteConvexHull

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Topology BigOperators
open CannasHarness.Chapter28OriginalOrbitCenteredConeChart
open CannasHarness.Chapter28ActualOriginalMomentFiniteConvexHull
open CannasHarness.Chapter28ActualRangeConeVertexFiniteness

theorem raw_same_original_readout_equals_hull_of_exact_extremes {G M E : Type*}
    [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x) (hμ : Continuous μ)
    (hC : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient G M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x) :
    ∃ V : Finset E, range μ = convexHull ℝ (V : Set E) ∧
      ∀ p : E, p ∈ V ↔ (∃ x : M, μ x = p) ∧
        ∀ a b : M, p ∈ openSegment ℝ (μ a) (μ b) → μ a = p := by
  classical
  obtain ⟨hV,hEq⟩ := actualOriginalMoment_eq_finite_exact_vertex_hull μ hInv hμ hC w
  refine ⟨hV.toFinset,?_⟩
  constructor
  · rw [hV.coe_toFinset]
    exact hEq
  · intro p
    rw [hV.mem_toFinset]
    constructor
    · intro hp
      exact ⟨hp.1,fun a b h => hp.2 (mem_range_self a) (mem_range_self b) h⟩
    · rintro ⟨hp,he⟩
      refine ⟨hp,?_⟩
      rintro _ ⟨a,rfl⟩ _ ⟨b,rfl⟩ h
      exact he a b h

theorem raw_each_original_value_has_weights_of_same_true_finite_vertices {G M E : Type*}
    [Group G] [MulAction G M] [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : M → E) (hInv : ∀ g : G, ∀ x : M, μ (g • x) = μ x) (hμ : Continuous μ)
    (hC : Convex ℝ (range μ))
    (w : ∀ x : MulAction.orbitRel.Quotient G M,
      OriginalOrbitCenteredConeChart (originalOrbitMomentReadout μ hInv) x) :
    ∃ V : Finset E, (V : Set E) = originalRangeExtremePoints (range μ) ∧
      ∀ x : M, ∃ a : E → ℝ, (∀ p ∈ V, 0 ≤ a p) ∧
        ∑ p ∈ V, a p = 1 ∧ ∑ p ∈ V, a p • p = μ x := by
  classical
  obtain ⟨hV,hEq⟩ := actualOriginalMoment_eq_finite_exact_vertex_hull μ hInv hμ hC w
  refine ⟨hV.toFinset,hV.coe_toFinset,fun x => ?_⟩
  apply (Finset.mem_convexHull' (R := ℝ)).mp
  rw [hV.coe_toFinset,← hEq]
  exact mem_range_self x

theorem raw_physical_compact_hull_without_a_chosen_inner_product {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (P : Set E) (hP : IsCompact P) (hC : Convex ℝ P)
    (hV : ({p ∈ P | ∀ ⦃a⦄, a ∈ P → ∀ ⦃b⦄, b ∈ P →
      p ∈ openSegment ℝ a b → a = p} : Set E).Finite) :
    P = convexHull ℝ {p ∈ P | ∀ ⦃a⦄, a ∈ P → ∀ ⦃b⦄, b ∈ P →
      p ∈ openSegment ℝ a b → a = p} :=
  actualFiniteDimensionalCompactConvex_eq_hull_of_finite_extremeValues P hP hC hV

#print axioms raw_same_original_readout_equals_hull_of_exact_extremes
#print axioms raw_each_original_value_has_weights_of_same_true_finite_vertices
#print axioms raw_physical_compact_hull_without_a_chosen_inner_product
