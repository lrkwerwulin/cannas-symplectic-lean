import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.StdBasis

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 550000
noncomputable section

open Set Function Module
namespace CannasHarness.Chapter29LiteralBookMarkActiveSlot

variable {K F U J : Type}
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

/-- The literal retained labels whose inequality is an equality at the
given physical covector. Integer rows are cast in the original coordinates. -/
abbrev literalBookMarkActiveLabel :=
  {i : ↥rows // q (fun k : K ↦ (normal i.val k : ℝ)) = bound i.val}

local notation "A" => literalBookMarkActiveLabel normal bound rows q
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

include B hRow in
/-- The book mark's enumerating map is actually injective. This is
derived from the full integral basis, not demanded of the labels. -/
theorem literalBookMark_idx_injective : Injective idx := by
  intro i j h
  have he : B (Sum.inl i) = B (Sum.inl j) :=
    (hRow i).trans ((congrArg normal h).trans (hRow j).symm)
  exact Sum.inl.inj (B.injective he)

/-- Slot to literal active label, using the actual input equalities. -/
def literalBookMarkActiveIndex (i : U) : A := ⟨⟨idx i,hIdx i⟩,hActive i⟩

local notation "ιA" => literalBookMarkActiveIndex normal bound rows q idx hIdx hActive

include B hRow hCover in
theorem literalBookMarkActiveIndex_bijective : Bijective ιA := by
  constructor
  · intro i j h
    exact literalBookMark_idx_injective normal B idx hRow
      (congrArg (fun a : A ↦ a.val.val) h)
  · intro a
    obtain ⟨i,hi⟩ := hCover a.val.val a.val.property a.property
    exact ⟨i,Subtype.ext (Subtype.ext hi)⟩

/-- The actual active labels and book slots are equivalent; both lack
of duplicates and absence of omitted active labels were derived above. -/
def literalBookMarkActiveSlotEquiv : U ≃ A :=
  Equiv.ofBijective ιA (literalBookMarkActiveIndex_bijective normal bound rows q B idx hIdx hRow hActive hCover)

local notation "eA" => literalBookMarkActiveSlotEquiv normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookMarkActiveSlotEquiv_label (i : U) :
    (eA i).val.val = idx i := rfl

theorem literalBookMarkActiveSlotEquiv_normal (a : A) :
    B (Sum.inl ((eA).symm a)) = normal a.val.val := by
  have h := congrArg (fun x : A ↦ x.val.val) ((eA).apply_symm_apply a)
  change idx ((eA).symm a) = a.val.val at h
  exact (hRow _).trans (congrArg normal h)

include B hIdx hRow hActive hCover in
theorem literalBookMarkActiveSlotEquiv_card [Fintype U] :
    Nat.card A = Fintype.card U := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (eA).symm

#print axioms literalBookMark_idx_injective
#print axioms literalBookMarkActiveIndex_bijective
#print axioms literalBookMarkActiveSlotEquiv
#print axioms literalBookMarkActiveSlotEquiv_label
#print axioms literalBookMarkActiveSlotEquiv_normal
#print axioms literalBookMarkActiveSlotEquiv_card
end CannasHarness.Chapter29LiteralBookMarkActiveSlot
