import CannasHarness.Chapter30ActualBorelCompactGeneratedSigmaRing
import Mathlib.Analysis.Real.Cardinality

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
open Set Topology MeasureTheory
namespace CannasHarness.Chapter30ActualBorelCompactSigmaRing.Raw

/-- The native noncompact real chart model, not a relabelled abstract
sigma-algebra, satisfies the precise compact-generation claim. -/
theorem raw_real_line_borel_exact_compact_sigma_ring (S : Set ℝ) :
    @MeasurableSet ℝ (borel ℝ) S ↔ ActualCompactSigmaRing S :=
  (actual_finite_dimensional_manifold_compact_sigma_ring_iff_borel (E:=ℝ) S).symm

/-- Literal set difference and countable union are the actual rules
generating the measurable family, with no complement axiom imposed. -/
theorem raw_real_compact_difference_countable_union (K V : ℕ→Set ℝ)
    (hK : ∀ n, IsCompact (K n)) (hV : ∀ n, IsCompact (V n)) :
    ActualCompactSigmaRing (⋃ n, K n \ V n) ∧
      @MeasurableSet ℝ (borel ℝ) (⋃ n,K n \ V n) := by
  have h := ActualCompactSigmaRing.iUnion (fun n=>K n \ V n)
    (fun n=>.sdiff (.ofCompact (hK n)) (.ofCompact (hV n)))
  exact ⟨h,actual_compact_generated_is_borel h⟩

/-- On the actual underlying uncountable set of reals, replacing
the usual topology by the discrete one invalidates the unrestricted
space claim, although its Borel sigma-algebra still contains univ. -/
theorem raw_discrete_real_univ_separates_borel_from_compact_sigma_ring :
    letI : TopologicalSpace ℝ := ⊥
    @MeasurableSet ℝ (borel ℝ) (univ:Set ℝ) ∧ ¬ActualCompactSigmaRing (univ:Set ℝ) := by
  letI : TopologicalSpace ℝ := ⊥
  letI : DiscreteTopology ℝ := ⟨rfl⟩
  exact actual_uncountable_discrete_borel_not_compact_sigma_ring (X:=ℝ)

#print axioms raw_real_line_borel_exact_compact_sigma_ring
#print axioms raw_real_compact_difference_countable_union
#print axioms raw_discrete_real_univ_separates_borel_from_compact_sigma_ring
end CannasHarness.Chapter30ActualBorelCompactSigmaRing.Raw
