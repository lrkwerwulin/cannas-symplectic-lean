import CannasHarness.Chapter26FiniteLieProduct
import CannasHarness.Chapter26RealLieIdealDerivedSpan

/-! On the true dependent product, the finite product radical is exactly the
product of the component radicals. The book's commutator criterion follows
from its own argument, not from an assumed implication from perfectness. -/

namespace CannasHarness.Smooth.Ch26LieProduct

variable {ι : Type*} (L : ι → Type*) [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℝ (L i)]

theorem project_radical_le (i : ι) :
    (solvableRadical (∀ j, L j)).map (project L i).toLinearMap ≤ solvableRadical (L i) := by
  rw [Submodule.map_le_iff_le_comap]
  apply sSup_le
  intro I hI
  rw [← Submodule.map_le_iff_le_comap]
  exact ideal_le_radical ⟨map_isIdeal_of_surjective _ (project_surjective L i) hI.1,
    map_eventually_bot _ hI.2⟩

/-- The zero-radical direction in fact works for any index type. -/
theorem product_radical_zero (h : ∀ i, solvableRadical (L i) = ⊥) :
    solvableRadical (∀ i, L i) = ⊥ := by
  apply eq_bot_iff.mpr
  intro x hx
  rw [Submodule.mem_bot]
  funext i
  have hi := project_radical_le L i (Submodule.mem_map.mpr ⟨x,hx,rfl⟩)
  rw [h i,Submodule.mem_bot] at hi
  exact hi

theorem insert_radical_le (i : ι) [DecidableEq ι] :
    (solvableRadical (L i)).map (insert L i).toLinearMap ≤ solvableRadical (∀ j, L j) := by
  rw [Submodule.map_le_iff_le_comap]
  apply sSup_le
  intro I hI
  rw [← Submodule.map_le_iff_le_comap]
  refine ideal_le_radical ⟨?_,map_eventually_bot _ hI.2⟩
  intro p z hz
  obtain ⟨x,hx,rfl⟩ := Submodule.mem_map.mp hz
  refine Submodule.mem_map.mpr ⟨⁅p i,x⁆,hI.1 (p i) x hx,?_⟩
  exact (bracket_insert L p i x).symm

/-- Equality of actual subsets: no abstract isomorphic replacement. -/
theorem finite_product_radical_mem_iff [Fintype ι] (x : ∀ i, L i) :
    x ∈ solvableRadical (∀ i, L i) ↔ ∀ i, x i ∈ solvableRadical (L i) := by
  classical
  refine ⟨fun hx i => project_radical_le L i (Submodule.mem_map.mpr ⟨x,hx,rfl⟩),?_⟩
  intro hx
  rw [← sum_insert L x]
  exact (solvableRadical (∀ i, L i)).sum_mem fun i _ =>
    insert_radical_le L i (Submodule.mem_map.mpr ⟨x i,hx i,rfl⟩)

theorem finite_product_bracketSpan_top_iff [Fintype ι] :
    bracketSpan (∀ i, L i) = ⊤ ↔ ∀ i, bracketSpan (L i) = ⊤ := by
  classical
  constructor
  · intro h i
    have m := map_bracketSpan_of_surjective (project L i) (project_surjective L i)
    rw [h,Submodule.map_top,LinearMap.range_eq_top.mpr (project_surjective L i)] at m
    exact m.symm
  · intro h
    apply top_unique
    intro x _
    rw [← sum_insert L x]
    apply (bracketSpan (∀ i, L i)).sum_mem
    intro i _
    have hle : bracketSpan (L i) ≤
        (bracketSpan (∀ j, L j)).comap (insert L i).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨⟨a,b⟩,rfl⟩
      change insert L i ⁅a,b⁆ ∈ bracketSpan (∀ j, L j)
      rw [(insert L i).map_lie]
      exact Submodule.subset_span ⟨(insert L i a,insert L i b),rfl⟩
    exact hle (h i ▸ Submodule.mem_top)

#print axioms project_radical_le
#print axioms product_radical_zero
#print axioms insert_radical_le
#print axioms finite_product_radical_mem_iff
#print axioms finite_product_bracketSpan_top_iff
end CannasHarness.Smooth.Ch26LieProduct
