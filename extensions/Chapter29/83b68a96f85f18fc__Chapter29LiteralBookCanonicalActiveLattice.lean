import CannasHarness.Chapter29LiteralBookMarkIntegralSplit

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section

open Set Function Module
open scoped BigOperators

namespace CannasHarness.Chapter29LiteralBookCanonicalActiveLattice

open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookMarkIntegralSplit

variable {K F : Type}
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) → ℝ)

local notation "A" => literalBookMarkActiveLabel normal bound rows q

/-- The integral inclusion on the literal face labels, defined without
choosing an ordering of active normals or an ambient complement. -/
def literalBookCanonicalInclusion : (A → ℤ) →ₗ[ℤ] (K → ℤ) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  exact {
    toFun := fun f => ∑ a : A, f a • normal a.val.val
    map_add' := by
      intro f g
      simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
    map_smul' := by
      intro m f
      simp only [Pi.smul_apply,RingHom.id_apply,Finset.smul_sum,smul_smul,smul_eq_mul] }

local notation "I" => literalBookCanonicalInclusion normal bound rows q

theorem literalBookCanonicalInclusion_apply (f : A → ℤ) :
    letI : Fintype A := Fintype.ofFinite A
    I f = ∑ a : A, f a • normal a.val.val := rfl

/-- The submodule of the original ambient period lattice defined by
the actual active rows, not by the coordinates of a complement. -/
abbrev literalBookCanonicalLattice : Submodule ℤ (K → ℤ) := (I).range

local notation "L" => literalBookCanonicalLattice normal bound rows q

theorem literalBookCanonicalLattice_eq_span :
    L = Submodule.span ℤ (range (fun a : A ↦ normal a.val.val)) := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  apply le_antisymm
  · rintro x ⟨f,rfl⟩
    rw [literalBookCanonicalInclusion_apply]
    exact Submodule.sum_mem _ fun a _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨a,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨a,rfl⟩
    refine ⟨(fun b : A ↦ if b = a then 1 else 0),?_⟩
    rw [literalBookCanonicalInclusion_apply]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [hb]
    · simp

section OneMark

variable {U J : Type} [Fintype U] [Fintype J]
variable (B : Basis (U ⊕ J) ℤ (K → ℤ))
  (idx : U → F)
  (hIdx : ∀ i, idx i ∈ rows)
  (hRow : ∀ i, B (Sum.inl i) = normal (idx i))
  (hActive : ∀ i, q (fun k : K ↦ (normal (idx i) k : ℝ)) = bound (idx i))
  (hCover : ∀ f ∈ rows, q (fun k : K ↦ (normal f k : ℝ)) = bound f → f ∈ range idx)

local notation "eB" => literalBookMarkActiveSlotEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "SB" => literalBookMarkCoefficientSplit normal bound rows q B idx hIdx hRow hActive hCover
local notation "NB" => literalBookMarkActiveNormalMap normal bound rows q B idx hIdx hRow hActive hCover

/-- The split inclusion of this actual mark is the canonical same-face
inclusion, using the given enumeration and its actual cover proof. -/
theorem literalBookMark_normalMap_eq_canonical : NB = I := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  apply LinearMap.ext
  intro f
  rw [literalBookMarkActiveNormalMap_formula,literalBookCanonicalInclusion_apply]
  exact Fintype.sum_equiv eB
    (fun i : U ↦ f (eB i) • normal (idx i))
    (fun a : A ↦ f a • normal a.val.val) (fun _ ↦ rfl)

theorem literalBookMark_canonical_coefficients (f : A → ℤ) : SB (I f) = (f,0) := by
  rw [← literalBookMark_normalMap_eq_canonical normal bound rows q B idx hIdx hRow hActive hCover]
  exact literalBookMarkActiveNormalMap_coefficients normal bound rows q B idx hIdx hRow hActive hCover f

include B hIdx hRow hActive hCover in
theorem literalBookMark_canonical_injective : Injective I := by
  intro f g h
  have hh := congrArg (fun x : (K → ℤ) ↦ (SB x).1) h
  rw [literalBookMark_canonical_coefficients,literalBookMark_canonical_coefficients] at hh
  exact hh

theorem literalBookMark_mem_canonical_iff (x : (K → ℤ)) :
    x ∈ L ↔ (SB x).2 = 0 := by
  change x ∈ (I).range ↔ _
  rw [← literalBookMark_normalMap_eq_canonical normal bound rows q B idx hIdx hRow hActive hCover]
  exact literalBookMarkActiveNormalMap_mem_range normal bound rows q B idx hIdx hRow hActive hCover x

/-- The inverse of the literal inclusion into its range recovers the
active coefficients computed by the original full split. The
injectivity proof, unlike the inclusion, may be supplied by a mark. -/
theorem literalBookMark_readout_eq_canonical_inverse (h : Injective I) (x : L) :
    (SB x.val).1 = (LinearEquiv.ofInjective I h).symm x := by
  let e : (A → ℤ) ≃ₗ[ℤ] L := LinearEquiv.ofInjective I h
  have hx : I (e.symm x) = x.val :=
    congrArg (fun y : L ↦ y.val) (e.apply_symm_apply x)
  change (SB x.val).1 = e.symm x
  rw [← hx,literalBookMark_canonical_coefficients]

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

local notation "eB" => literalBookMarkActiveSlotEquiv normal bound rows q B idx hIdx hRow hActive hCover
local notation "eD" => literalBookMarkActiveSlotEquiv normal bound rows q D idx' hIdx' hRow' hActive' hCover'
local notation "SB" => literalBookMarkCoefficientSplit normal bound rows q B idx hIdx hRow hActive hCover
local notation "SD" => literalBookMarkCoefficientSplit normal bound rows q D idx' hIdx' hRow' hActive' hCover'
local notation "NB" => literalBookMarkActiveNormalMap normal bound rows q B idx hIdx hRow hActive hCover
local notation "ND" => literalBookMarkActiveNormalMap normal bound rows q D idx' hIdx' hRow' hActive' hCover'

theorem literalBookTwoMarks_same_inclusion : NB = ND :=
  (literalBookMark_normalMap_eq_canonical normal bound rows q B idx hIdx hRow hActive hCover).trans
    (literalBookMark_normalMap_eq_canonical normal bound rows q D idx' hIdx' hRow' hActive' hCover').symm

/-- Both original marks read exactly the same coefficients on the
canonical active lattice. This is not equality of the projections on
the entire ambient lattice. -/
theorem literalBookTwoMarks_same_readout_on_active (x : L) : (SB x.val).1 = (SD x.val).1 := by
  have hi := literalBookMark_canonical_injective normal bound rows q B idx hIdx hRow hActive hCover
  exact (literalBookMark_readout_eq_canonical_inverse normal bound rows q B idx hIdx hRow hActive
    hCover hi x).trans (literalBookMark_readout_eq_canonical_inverse normal bound rows q D idx'
      hIdx' hRow' hActive' hCover' hi x).symm

theorem literalBookTwoMarks_same_basis_coordinate_on_active (x : L) (a : A) :
    B.equivFun x.val (Sum.inl ((eB).symm a)) = D.equivFun x.val (Sum.inl ((eD).symm a)) :=
  congrFun (literalBookTwoMarks_same_readout_on_active normal bound rows q B idx hIdx hRow hActive
    hCover D idx' hIdx' hRow' hActive' hCover' x) a

theorem literalBookTwoMarks_zero_complement_iff (x : (K → ℤ)) :
    (SB x).2 = 0 ↔ (SD x).2 = 0 :=
  (literalBookMark_mem_canonical_iff normal bound rows q B idx hIdx hRow hActive hCover x).symm.trans
    (literalBookMark_mem_canonical_iff normal bound rows q D idx' hIdx' hRow' hActive' hCover' x)

end TwoMarks

#print axioms literalBookCanonicalInclusion_apply
#print axioms literalBookCanonicalLattice_eq_span
#print axioms literalBookMark_normalMap_eq_canonical
#print axioms literalBookMark_canonical_coefficients
#print axioms literalBookMark_canonical_injective
#print axioms literalBookMark_mem_canonical_iff
#print axioms literalBookMark_readout_eq_canonical_inverse
#print axioms literalBookTwoMarks_same_inclusion
#print axioms literalBookTwoMarks_same_readout_on_active
#print axioms literalBookTwoMarks_same_basis_coordinate_on_active
#print axioms literalBookTwoMarks_zero_complement_iff

end CannasHarness.Chapter29LiteralBookCanonicalActiveLattice
