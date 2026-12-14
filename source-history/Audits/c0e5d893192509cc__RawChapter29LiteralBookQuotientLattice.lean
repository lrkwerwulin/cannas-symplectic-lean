import CannasHarness.Chapter29LiteralBookQuotientLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section

open Set Function Module
open scoped BigOperators
namespace RawChapter29LiteralBookQuotientLattice

open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookMarkIntegralSplit
open CannasHarness.Chapter29LiteralBookCanonicalActiveLattice
open CannasHarness.Chapter29LiteralBookQuotientLattice

variable {K F U J U' J' : Type} [Fintype K] [Fintype U] [Fintype J] [Fintype U'] [Fintype J']
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) →L[ℝ] ℝ)

local notation "A" => {i : ↥rows // q (fun k : K ↦ (normal i.val k : ℝ)) = bound i.val}
local notation "L" => literalBookCanonicalLattice normal bound rows q
local notation "Q" => ((K → ℤ) ⧸ L)

variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hi : ∀ i, idx i ∈ rows)
  (hr : ∀ i, B (Sum.inl i) = normal (idx i))
  (ha : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hc : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)
variable (D : Basis (U' ⊕ J') ℤ (K → ℤ))
  (idx' : U' → F)
  (hi' : ∀ i, idx' i ∈ rows)
  (hr' : ∀ i, D (Sum.inl i) = normal (idx' i))
  (ha' : ∀ i, q (fun k : K ↦ (normal (idx' i) k : ℝ)) = bound (idx' i))
  (hc' : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx')

local notation "EB" => literalBookMarkQuotientEquiv normal bound rows q B idx hi hr ha hc
local notation "SB" => literalBookMarkCoefficientSplit normal bound rows q B idx hi hr ha hc
local notation "SD" => literalBookMarkCoefficientSplit normal bound rows q D idx' hi' hr' ha' hc'
local notation "T" => literalBookMarkQuotientTransition normal bound rows q B idx hi hr ha hc
  D idx' hi' hr' ha' hc'

omit [Fintype K] in
theorem raw_literal_quotient_inverse_from_original_complement (x : K → ℤ) (c : J → ℤ) :
    EB ((L).mkQ x) = (SB x).2 ∧ (EB).symm c = (L).mkQ (∑ j : J, c j • B (Sum.inr j)) :=
  ⟨literalBookMarkQuotientEquiv_mkQ normal bound rows q B idx hi hr ha hc x,
    literalBookMarkQuotientEquiv_inverse_sum normal bound rows q B idx hi hr ha hc c⟩

omit [Fintype K] in
theorem raw_original_classes_equal_iff_same_original_complement_readout (x y : K → ℤ) :
    ((L).mkQ x = (L).mkQ y) ↔ (SB x).2 = (SB y).2 := by
  rw [← literalBookMarkQuotientEquiv_mkQ normal bound rows q B idx hi hr ha hc x,
      ← literalBookMarkQuotientEquiv_mkQ normal bound rows q B idx hi hr ha hc y]
  exact ⟨congrArg (EB), fun h => (EB).injective h⟩

omit [Fintype K] in
include hi hr ha hc in
theorem raw_original_active_column_dies_actual_complement_columns_are_basis (a : A) :
    (L).mkQ (normal a.val.val) = 0 ∧
      ∃ b : Basis J ℤ Q, ∀ j : J, b j = (L).mkQ (B (Sum.inr j)) := by
  refine ⟨?_,literalBookMarkQuotientBasis normal bound rows q B idx hi hr ha hc,?_⟩
  · have h : normal a.val.val ∈ L := by
      rw [literalBookCanonicalLattice_eq_span]
      exact Submodule.subset_span ⟨a,rfl⟩
    rw [Submodule.mkQ_apply,Submodule.Quotient.mk_eq_zero]
    exact h
  · exact literalBookMarkQuotientBasis_actual_columns normal bound rows q B idx hi hr ha hc

omit [Fintype K] in
theorem raw_same_original_class_transition_on_actual_complement_coordinates (x : K → ℤ) :
    T ((SB x).2) = (SD x).2 :=
  literalBookMarkQuotientTransition_same_class normal bound rows q B idx hi hr ha hc
    D idx' hi' hr' ha' hc' x

omit [Fintype K] in
include hi hr ha hc hi' hr' ha' hc' in
theorem raw_actual_forward_and_reverse_complement_integer_matrices_mutually_inverse :
    let forward : (J → ℤ) → (J' → ℤ) :=
      fun c k ↦ ∑ j : J, c j * D.repr (B (Sum.inr j)) (Sum.inr k)
    let backward : (J' → ℤ) → (J → ℤ) :=
      fun d j ↦ ∑ k : J', d k * B.repr (D (Sum.inr k)) (Sum.inr j)
    LeftInverse backward forward ∧ RightInverse backward forward := by
  dsimp only
  let forward : (J → ℤ) → (J' → ℤ) :=
    fun c k ↦ ∑ j : J, c j * D.repr (B (Sum.inr j)) (Sum.inr k)
  let backward : (J' → ℤ) → (J → ℤ) :=
    fun d j ↦ ∑ k : J', d k * B.repr (D (Sum.inr k)) (Sum.inr j)
  have hf (c : J → ℤ) : forward c = T c := funext (fun k =>
    (literalBookMarkQuotientTransition_integer_matrix normal bound rows q B idx hi hr ha hc
      D idx' hi' hr' ha' hc' c k).symm)
  have hb (d : J' → ℤ) : backward d = (T).symm d := funext (fun j =>
    (literalBookMarkQuotientTransition_inverse_integer_matrix normal bound rows q B idx hi hr ha hc
      D idx' hi' hr' ha' hc' d j).symm)
  change LeftInverse backward forward ∧ RightInverse backward forward
  constructor
  · intro c
    rw [hb,hf,(T).symm_apply_apply]
  · intro d
    rw [hf,hb,(T).apply_symm_apply]

#print axioms raw_literal_quotient_inverse_from_original_complement
#print axioms raw_original_classes_equal_iff_same_original_complement_readout
#print axioms raw_original_active_column_dies_actual_complement_columns_are_basis
#print axioms raw_same_original_class_transition_on_actual_complement_coordinates
#print axioms raw_actual_forward_and_reverse_complement_integer_matrices_mutually_inverse

end RawChapter29LiteralBookQuotientLattice
