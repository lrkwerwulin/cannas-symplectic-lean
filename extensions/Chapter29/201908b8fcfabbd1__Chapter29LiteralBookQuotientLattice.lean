import CannasHarness.Chapter29LiteralBookCanonicalActiveLattice
import Mathlib.LinearAlgebra.Quotient.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 850000
noncomputable section

open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookQuotientLattice

open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookMarkIntegralSplit
open CannasHarness.Chapter29LiteralBookCanonicalActiveLattice

variable {K F : Type}
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "A" => literalBookMarkActiveLabel normal bound rows q
local notation "L" => literalBookCanonicalLattice normal bound rows q

/-- The literal quotient of the unchanged ambient integer lattice
by the integer span of the active original rows. -/
abbrev literalBookFaceQuotient : Type := (K → ℤ) ⧸ L

local notation "Q" => literalBookFaceQuotient normal bound rows q

section OneMark

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "SB" => literalBookMarkCoefficientSplit normal bound rows q B idx hIdx hRow hActive hCover

/-- The representative of a tuple of original complement coordinates
with all active coordinates zero. -/
def literalBookMarkComplementVector : (J → ℤ) →ₗ[ℤ] (K → ℤ) :=
  (SB).symm.toLinearMap.comp (LinearMap.inr ℤ (A → ℤ) (J → ℤ))

local notation "CB" => literalBookMarkComplementVector normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookMarkComplementVector_coefficients (c : J → ℤ) : SB (CB c) = (0,c) :=
  (SB).apply_symm_apply (0,c)

theorem literalBookMarkComplementVector_sum (c : J → ℤ) :
    CB c = ∑ j : J, c j • B (Sum.inr j) := by
  change (SB).symm (0,c) = _
  rw [literalBookMarkCoefficientSplit_symm,Basis.equivFun_symm_apply,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_smul,Finset.sum_const_zero,zero_add]

/-- The original complement coordinate map kills precisely the
canonical active lattice, so its evaluation on a quotient class is
well-defined without an identification of the label orderings. -/
def literalBookMarkQuotientReadout : Q →ₗ[ℤ] (J → ℤ) :=
  (L).liftQ ((LinearMap.snd ℤ (A → ℤ) (J → ℤ)).comp (SB).toLinearMap) <| by
    intro x hx
    exact LinearMap.mem_ker.mpr
      ((literalBookMark_mem_canonical_iff normal bound rows q B idx hIdx hRow hActive hCover x).mp hx)

local notation "RB" => literalBookMarkQuotientReadout normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookMarkQuotientReadout_mkQ (x : K → ℤ) :
    RB ((L).mkQ x) = (SB x).2 := rfl

/-- This equivalence uses the actual quotient map and original
coordinate projection. Its inverse uses the chosen complement,
not a projectivity-based existence witness. -/
def literalBookMarkQuotientEquiv : Q ≃ₗ[ℤ] (J → ℤ) := by
  let s := (L).mkQ.comp (CB)
  apply LinearEquiv.ofLinear (RB) s
  · apply LinearMap.ext
    intro c
    change RB ((L).mkQ (CB c)) = c
    rw [literalBookMarkQuotientReadout_mkQ,literalBookMarkComplementVector_coefficients]
  · apply LinearMap.ext
    intro y
    obtain ⟨x,rfl⟩ := (L).mkQ_surjective y
    change (L).mkQ (CB (RB ((L).mkQ x))) = (L).mkQ x
    rw [literalBookMarkQuotientReadout_mkQ]
    symm
    apply (Submodule.Quotient.eq (L)).mpr
    apply (literalBookMark_mem_canonical_iff normal bound rows q B idx hIdx hRow hActive hCover _).mpr
    rw [map_sub]
    change (SB x).2 - (SB (CB (SB x).2)).2 = 0
    rw [literalBookMarkComplementVector_coefficients,sub_self]

local notation "EB" => literalBookMarkQuotientEquiv normal bound rows q B idx hIdx hRow hActive hCover

theorem literalBookMarkQuotientEquiv_mkQ (x : K → ℤ) :
    EB ((L).mkQ x) = (SB x).2 := rfl

theorem literalBookMarkQuotientEquiv_inverse_sum (c : J → ℤ) :
    (EB).symm c = (L).mkQ (∑ j : J, c j • B (Sum.inr j)) := by
  change (L).mkQ (CB c) = _
  rw [literalBookMarkComplementVector_sum]

/-- Quotient basis indexed by the actual original complement slots. -/
def literalBookMarkQuotientBasis : Basis J ℤ Q :=
  (Pi.basisFun ℤ J).map (EB).symm

theorem literalBookMarkQuotientBasis_actual_columns (j : J) :
    literalBookMarkQuotientBasis normal bound rows q B idx hIdx hRow hActive hCover j =
      (L).mkQ (B (Sum.inr j)) := by
  classical
  apply (EB).injective
  change EB ((EB).symm (Pi.basisFun ℤ J j)) = EB ((L).mkQ (B (Sum.inr j)))
  rw [(EB).apply_symm_apply,literalBookMarkQuotientEquiv_mkQ,Pi.basisFun_apply]
  funext k
  rw [literalBookMarkCoefficientSplit_snd,Basis.equivFun_self,Pi.single_apply]
  by_cases hk : j = k
  · subst k
    simp
  · have hne : (Sum.inr j : U ⊕ J) ≠ Sum.inr k := fun h => hk (Sum.inr.inj h)
    simp only [if_neg (Ne.symm hk), if_neg hne]

end OneMark

section TwoMarks

variable {U J U' J' : Type} [Fintype U] [Fintype J] [Fintype U'] [Fintype J']
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)
variable (D : Basis (U' ⊕ J') ℤ (K → ℤ))
  (idx' : U' → F)
  (hIdx' : ∀ i, idx' i ∈ rows)
  (hRow' : ∀ i, D (Sum.inl i) = normal (idx' i))
  (hActive' : ∀ i, q (fun k : K ↦ (normal (idx' i) k : ℝ)) = bound (idx' i))
  (hCover' : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx')

local notation "SB" => literalBookMarkCoefficientSplit normal bound rows q B idx hIdx hRow hActive hCover
local notation "SD" => literalBookMarkCoefficientSplit normal bound rows q D idx' hIdx' hRow' hActive' hCover'
local notation "EB" => literalBookMarkQuotientEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "ED" => literalBookMarkQuotientEquiv normal bound rows q D idx' hIdx' hRow' hActive' hCover'

/-- Actual change of integral complement coordinates, via the
identical quotient of the identical ambient integer lattice. -/
def literalBookMarkQuotientTransition : (J → ℤ) ≃ₗ[ℤ] (J' → ℤ) :=
  (EB).symm.trans (ED)

local notation "T" => literalBookMarkQuotientTransition normal bound rows q B idx hIdx hRow hActive
  hCover D idx' hIdx' hRow' hActive' hCover'

theorem literalBookMarkQuotientTransition_same_class (x : K → ℤ) :
    T ((SB x).2) = (SD x).2 := by
  rw [← literalBookMarkQuotientEquiv_mkQ normal bound rows q B idx hIdx hRow hActive hCover,
    ← literalBookMarkQuotientEquiv_mkQ normal bound rows q D idx' hIdx' hRow' hActive' hCover']
  change ED ((EB).symm (EB ((L).mkQ x))) = _
  rw [(EB).symm_apply_apply]

/-- Actual integer matrix coefficients of the quotient transition,
with the new basis reading the old basis's complement columns. -/
theorem literalBookMarkQuotientTransition_integer_matrix (c : J → ℤ) (j' : J') :
    T c j' = ∑ j : J, c j * D.repr (B (Sum.inr j)) (Sum.inr j') := by
  change ED ((EB).symm c) j' = _
  rw [literalBookMarkQuotientEquiv_inverse_sum,literalBookMarkQuotientEquiv_mkQ]
  let p : (K → ℤ) →ₗ[ℤ] (J' → ℤ) :=
    (LinearMap.snd ℤ (A → ℤ) (J' → ℤ)).comp (SD).toLinearMap
  change p (∑ j : J, c j • B (Sum.inr j)) j' = _
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  exact Finset.sum_congr rfl (fun j _ ↦ by
    change c j * D.equivFun (B (Sum.inr j)) (Sum.inr j') = _
    rw [Basis.equivFun_apply])

theorem literalBookMarkQuotientTransition_inverse_integer_matrix (c : J' → ℤ) (j : J) :
    (T).symm c j = ∑ j' : J', c j' * B.repr (D (Sum.inr j')) (Sum.inr j) :=
  literalBookMarkQuotientTransition_integer_matrix normal bound rows q D idx' hIdx' hRow' hActive'
    hCover' B idx hIdx hRow hActive hCover c j

end TwoMarks

#print axioms literalBookMarkComplementVector_coefficients
#print axioms literalBookMarkComplementVector_sum
#print axioms literalBookMarkQuotientReadout_mkQ
#print axioms literalBookMarkQuotientEquiv_mkQ
#print axioms literalBookMarkQuotientEquiv_inverse_sum
#print axioms literalBookMarkQuotientBasis_actual_columns
#print axioms literalBookMarkQuotientTransition_same_class
#print axioms literalBookMarkQuotientTransition_integer_matrix
#print axioms literalBookMarkQuotientTransition_inverse_integer_matrix
end CannasHarness.Chapter29LiteralBookQuotientLattice
