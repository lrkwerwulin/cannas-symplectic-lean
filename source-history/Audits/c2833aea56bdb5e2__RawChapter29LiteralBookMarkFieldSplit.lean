import CannasHarness.Chapter29LiteralBookMarkIntegralSplit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function Module
open scoped BigOperators
namespace RawChapter29LiteralBookMarkFieldSplit
open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookMarkIntegralSplit

variable {K F U J : Type} [Fintype K] [Fintype U] [Fintype J]
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) →L[ℝ] ℝ)
local notation "A" => {i : ↥rows // q (fun k : K ↦ (normal i.val k : ℝ)) = bound i.val}
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "eA" => literalBookMarkActiveSlotEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "S" => literalBookMarkCoefficientSplit normal bound rows q B idx hIdx hRow hActive hCover
local notation "N" => literalBookMarkActiveNormalMap normal bound rows q B idx hIdx hRow hActive hCover

omit [Fintype K] [Fintype U] [Fintype J] in
include B hRow in
theorem raw_mark_idx_injectivity_is_derived : Injective idx :=
  literalBookMark_idx_injective normal B idx hRow

omit [Fintype K] [Fintype U] [Fintype J] in
include B hIdx hRow hActive hCover in
theorem raw_actual_same_labels_all_covered_no_spare_slots :
    ∃ e : U ≃ A, (∀ i, (e i).val.val = idx i) ∧
      ∀ a : A, B (Sum.inl (e.symm a)) = normal a.val.val :=
  ⟨eA,literalBookMarkActiveSlotEquiv_label normal bound rows q B idx hIdx hRow hActive hCover,
      literalBookMarkActiveSlotEquiv_normal normal bound rows q B idx hIdx hRow hActive hCover⟩

omit [Fintype K] in
include hIdx hRow hActive hCover in
theorem raw_actual_lattice_split_both_unscaled_projections :
    ∃ L : (K → ℤ) ≃ₗ[ℤ] (A → ℤ) × (J → ℤ),
      (∀ (x : (K → ℤ)) (a : A), (L x).1 a = B.equivFun x (Sum.inl ((eA).symm a))) ∧
      ∀ (x : (K → ℤ)) (j : J), (L x).2 j = B.equivFun x (Sum.inr j) :=
  ⟨S,literalBookMarkCoefficientSplit_fst normal bound rows q B idx hIdx hRow hActive hCover,
    literalBookMarkCoefficientSplit_snd normal bound rows q B idx hIdx hRow hActive hCover⟩

include B hIdx hRow hActive hCover in
theorem raw_actual_lattice_readout_of_same_literal_active_labels (a : A) :
    ∃ d : K → ℤ,
      (∑ k, d k * normal a.val.val k) = 1 ∧
      ∀ r : A, r ≠ a → (∑ k, d k * normal r.val.val k) = 0 :=
  literalBookMark_exists_integer_readout normal bound rows q B idx hIdx hRow hActive hCover a

omit [Fintype K] in
theorem raw_actual_literal_combination_and_rank_complement (f : A → ℤ) :
    N f = ∑ i : U, f (eA i) • normal (idx i) ∧ S (N f) = (f,0) :=
  ⟨literalBookMarkActiveNormalMap_formula normal bound rows q B idx hIdx hRow hActive hCover f,
    literalBookMarkActiveNormalMap_coefficients normal bound rows q B idx hIdx hRow hActive hCover f⟩

omit [Fintype K] in
theorem raw_actual_literal_span_is_saturated (x : (K → ℤ)) (m : ℤ) (hm : m ≠ 0) :
    m • x ∈ (N).range ↔ x ∈ (N).range :=
  literalBookMarkActiveNormalMap_saturated normal bound rows q B idx hIdx hRow hActive hCover x m hm

#print axioms raw_mark_idx_injectivity_is_derived
#print axioms raw_actual_same_labels_all_covered_no_spare_slots
#print axioms raw_actual_lattice_split_both_unscaled_projections
#print axioms raw_actual_lattice_readout_of_same_literal_active_labels
#print axioms raw_actual_literal_combination_and_rank_complement
#print axioms raw_actual_literal_span_is_saturated
end RawChapter29LiteralBookMarkFieldSplit
