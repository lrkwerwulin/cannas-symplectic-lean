import CannasHarness.Chapter26FiniteLieProductSemisimple

open scoped CannasHarness.Smooth.Ch26LieProduct
open CannasHarness.Smooth.Ch26LieProduct

section RawFiniteProduct
variable {ι : Type*} {L : ι → Type*} [∀ i, LieRing (L i)] [∀ i, LieAlgebra ℝ (L i)]

example (x y : ∀ i, L i) (i : ι) : (⁅x,y⁆ : ∀ i, L i) i = ⁅x i,y i⁆ := rfl

theorem raw_zero_actual_finite_product_radical [Fintype ι]
    (h : ∀ i, sSup {I : Submodule ℝ (L i) |
      (∀ a b : L i, b ∈ I → ⁅a,b⁆ ∈ I) ∧ ∃ k, derivedIter k I = ⊥} = ⊥) :
    sSup {I : Submodule ℝ (∀ i, L i) |
      (∀ a b : ∀ i, L i, b ∈ I → ⁅a,b⁆ ∈ I) ∧ ∃ k, derivedIter k I = ⊥} = ⊥ :=
  product_radical_zero L h

theorem raw_actual_derived_first_step (I : Submodule ℝ (∀ i, L i)) :
    derivedIter 1 I = Submodule.span ℝ
      (Set.range (fun p : I × I => ⁅(p.1 : ∀ i, L i),(p.2 : ∀ i, L i)⁆)) := rfl

theorem raw_radical_is_exactly_coordinatewise [Fintype ι] (x : ∀ i, L i) :
    x ∈ (sSup {I : Submodule ℝ (∀ i, L i) | IsSolvableIdeal I}) ↔
      ∀ i, x i ∈ (sSup {I : Submodule ℝ (L i) | IsSolvableIdeal I}) :=
  finite_product_radical_mem_iff L x

theorem raw_book_commutator_span_criterion [Fintype ι] :
    Submodule.span ℝ (Set.range (fun p : (∀ i, L i) × (∀ i, L i) => ⁅p.1,p.2⁆)) = ⊤ ↔
      ∀ i, Submodule.span ℝ (Set.range (fun p : L i × L i => ⁅p.1,p.2⁆)) = ⊤ :=
  finite_product_bracketSpan_top_iff L
end RawFiniteProduct

#print axioms raw_zero_actual_finite_product_radical
#print axioms raw_radical_is_exactly_coordinatewise
#print axioms raw_book_commutator_span_criterion
