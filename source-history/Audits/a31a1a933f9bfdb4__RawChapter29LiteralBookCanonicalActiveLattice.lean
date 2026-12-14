import CannasHarness.Chapter29LiteralBookCanonicalActiveLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 650000
noncomputable section

open Set Function Module
open scoped BigOperators
namespace RawChapter29LiteralBookCanonicalActiveLattice

open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookMarkIntegralSplit
open CannasHarness.Chapter29LiteralBookCanonicalActiveLattice

section TwoMarks
variable {K F U J U' J' : Type} [Fintype K] [Fintype U] [Fintype J] [Fintype U'] [Fintype J']
variable (normal : F → K → ℤ) (bound : F → ℝ) (rows : Finset F)
  (q : (K → ℝ) →L[ℝ] ℝ)

local notation "A" => {i : ↥rows // q (fun k : K ↦ (normal i.val k : ℝ)) = bound i.val}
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

local notation "eB" => literalBookMarkActiveSlotEquiv normal bound rows q B idx hi hr ha hc
local notation "eD" => literalBookMarkActiveSlotEquiv normal bound rows q D idx' hi' hr' ha' hc'
local notation "SB" => literalBookMarkCoefficientSplit normal bound rows q B idx hi hr ha hc
local notation "SD" => literalBookMarkCoefficientSplit normal bound rows q D idx' hi' hr' ha' hc'
local notation "NB" => literalBookMarkActiveNormalMap normal bound rows q B idx hi hr ha hc
local notation "ND" => literalBookMarkActiveNormalMap normal bound rows q D idx' hi' hr' ha' hc'
local notation "I" => literalBookCanonicalInclusion normal bound rows q

omit [Fintype K] in
theorem raw_literal_covector_basis_sums_agree_for_two_original_marks :
    NB = I ∧ ND = I ∧ NB = ND :=
  ⟨literalBookMark_normalMap_eq_canonical normal bound rows q B idx hi hr ha hc,
    literalBookMark_normalMap_eq_canonical normal bound rows q D idx' hi' hr' ha' hc',
    literalBookTwoMarks_same_inclusion normal bound rows q B idx hi hr ha hc D idx' hi' hr' ha' hc'⟩

omit [Fintype K] in
theorem raw_actual_coefficients_agree_on_span_not_all_vectors
    (x : K → ℤ) (hx : x ∈ Submodule.span ℤ (range (fun a : A ↦ normal a.val.val))) (a : A) :
    B.equivFun x (Sum.inl ((eB).symm a)) = D.equivFun x (Sum.inl ((eD).symm a)) := by
  let y : literalBookCanonicalLattice normal bound rows q :=
    ⟨x,by rw [literalBookCanonicalLattice_eq_span]; exact hx⟩
  exact literalBookTwoMarks_same_basis_coordinate_on_active normal bound rows q B idx hi hr ha hc
    D idx' hi' hr' ha' hc' y a

omit [Fintype K] in
theorem raw_literal_zero_complement_is_the_same_face_span (x : K → ℤ) :
    ((SB x).2 = 0 ↔ x ∈ Submodule.span ℤ (range (fun a : A ↦ normal a.val.val))) ∧
    ((SD x).2 = 0 ↔ x ∈ Submodule.span ℤ (range (fun a : A ↦ normal a.val.val))) := by
  rw [← literalBookCanonicalLattice_eq_span normal bound rows q]
  exact ⟨(literalBookMark_mem_canonical_iff normal bound rows q B idx hi hr ha hc x).symm,
    (literalBookMark_mem_canonical_iff normal bound rows q D idx' hi' hr' ha' hc' x).symm⟩

end TwoMarks

section Rectangle

abbrev PlaneIndex := Unit ⊕ Unit
abbrev RectangleLabel := Bool × Bool

def leftSlot : PlaneIndex := Sum.inl ()
def rightSlot : PlaneIndex := Sum.inr ()
def planeVec (a b : ℤ) : PlaneIndex → ℤ := Sum.elim (fun _ ↦ a) (fun _ ↦ b)

-- The exact directions and bounds of [-1,0] × [0,1].
def rectangleNormal : RectangleLabel → PlaneIndex → ℤ
  | (false,false) => planeVec 1 0
  | (false,true) => planeVec (-1) 0
  | (true,false) => planeVec 0 (-1)
  | (true,true) => planeVec 0 1

def rectangleBound : RectangleLabel → ℝ
  | (false,false) => 0
  | (false,true) => 1
  | (true,false) => 0
  | (true,true) => 1

def rectangleRows : Finset RectangleLabel := Finset.univ
def rectangleAnchor : (PlaneIndex → ℝ) →L[ℝ] ℝ :=
  (1 / 2 : ℝ) • ContinuousLinearMap.proj rightSlot

theorem rectangleAnchor_apply (x : PlaneIndex → ℝ) :
    rectangleAnchor x = (1 / 2 : ℝ) * x rightSlot := rfl

def rectangleIdx : Unit → RectangleLabel := fun _ ↦ (false,false)

theorem raw_rectangle_actual_anchor_feasible (f : RectangleLabel) :
    rectangleAnchor (fun k ↦ (rectangleNormal f k : ℝ)) ≤ rectangleBound f := by
  rcases f with ⟨x,y⟩
  cases x <;> cases y <;> norm_num [rectangleAnchor_apply,rightSlot,rectangleNormal,rectangleBound,planeVec]

theorem rectangleIdx_mem (i : Unit) : rectangleIdx i ∈ rectangleRows :=
  Finset.mem_univ _

theorem rectangleIdx_active (i : Unit) :
    rectangleAnchor (fun k ↦ (rectangleNormal (rectangleIdx i) k : ℝ)) = rectangleBound (rectangleIdx i) := by
  norm_num [rectangleIdx,rectangleAnchor_apply,rightSlot,rectangleNormal,rectangleBound,planeVec]

theorem rectangleIdx_cover :
    ∀ f ∈ rectangleRows, rectangleAnchor (fun k ↦ (rectangleNormal f k : ℝ)) = rectangleBound f →
      f ∈ range rectangleIdx := by
  intro f _
  rcases f with ⟨x,y⟩
  cases x <;> cases y
  · exact fun _ => ⟨(),rfl⟩
  all_goals
    intro h
    norm_num [rectangleAnchor_apply,rightSlot,rectangleNormal,rectangleBound,planeVec] at h

def rectangleBasis : Basis (Unit ⊕ Unit) ℤ (PlaneIndex → ℤ) :=
  Pi.basisFun ℤ PlaneIndex

theorem rectangleBasis_keeps_row (i : Unit) :
    rectangleBasis (Sum.inl i) = rectangleNormal (rectangleIdx i) := by
  cases i
  funext k
  rcases k with ⟨⟩ | ⟨⟩ <;>
    simp [rectangleBasis,rectangleIdx,rectangleNormal,planeVec]

/-- The true integral change (x,y) ↦ (x+y,y), inverse (x−y,y). -/
def rectangleShear : (PlaneIndex → ℤ) ≃ₗ[ℤ] (PlaneIndex → ℤ) where
  toFun x := planeVec (x leftSlot + x rightSlot) (x rightSlot)
  invFun y := planeVec (y leftSlot - y rightSlot) (y rightSlot)
  left_inv := by
    intro x; funext k
    rcases k with ⟨⟩ | ⟨⟩
    · simp [planeVec,leftSlot,rightSlot]
    · rfl
  right_inv := by
    intro y; funext k
    rcases k with ⟨⟩ | ⟨⟩
    · simp [planeVec,leftSlot,rightSlot]
    · rfl
  map_add' := by
    intro x y; funext k
    rcases k with ⟨⟩ | ⟨⟩
    · simp [planeVec,add_add_add_comm]
    · rfl
  map_smul' := by
    intro m y; funext k
    rcases k with ⟨⟩ | ⟨⟩
    · simp [planeVec,mul_add]
    · rfl

def rectangleShearBasis : Basis (Unit ⊕ Unit) ℤ (PlaneIndex → ℤ) :=
  rectangleBasis.map rectangleShear

theorem rectangleShearBasis_keeps_row (i : Unit) :
    rectangleShearBasis (Sum.inl i) = rectangleNormal (rectangleIdx i) := by
  rw [rectangleShearBasis,Basis.map_apply,rectangleBasis_keeps_row]
  funext k
  rcases k with ⟨⟩ | ⟨⟩ <;> rfl

local notation "L" =>
  literalBookCanonicalLattice rectangleNormal rectangleBound rectangleRows rectangleAnchor
local notation "S₀" => literalBookMarkCoefficientSplit rectangleNormal rectangleBound rectangleRows
  rectangleAnchor rectangleBasis rectangleIdx rectangleIdx_mem rectangleBasis_keeps_row
  rectangleIdx_active rectangleIdx_cover
local notation "S₁" => literalBookMarkCoefficientSplit rectangleNormal rectangleBound rectangleRows
  rectangleAnchor rectangleShearBasis rectangleIdx rectangleIdx_mem rectangleShearBasis_keeps_row
  rectangleIdx_active rectangleIdx_cover
local notation "A" => literalBookMarkActiveLabel rectangleNormal rectangleBound rectangleRows rectangleAnchor

def rectangleLiteralActive : A := ⟨⟨rectangleIdx (),rectangleIdx_mem ()⟩,rectangleIdx_active ()⟩

theorem raw_rectangle_sheared_complement_changes_ambient_projection :
    let x : PlaneIndex → ℤ := planeVec 0 1
    x ∉ L ∧ (S₀ x).1 rectangleLiteralActive = 0 ∧ (S₁ x).1 rectangleLiteralActive = -1 := by
  let x : PlaneIndex → ℤ := planeVec 0 1
  have h0 : (S₀ x).1 rectangleLiteralActive = 0 := by
    rw [literalBookMarkCoefficientSplit_fst,Basis.equivFun_apply]
    change (Pi.basisFun ℤ PlaneIndex).repr x (Sum.inl _) = 0
    rw [Pi.basisFun_repr]
    rfl
  have h1 : (S₁ x).1 rectangleLiteralActive = -1 := by
    rw [literalBookMarkCoefficientSplit_fst,Basis.equivFun_apply]
    change (Pi.basisFun ℤ PlaneIndex).repr (rectangleShear.symm x) (Sum.inl _) = -1
    rw [Pi.basisFun_repr]
    rfl
  have hn : x ∉ L := by
    intro hx
    have he := literalBookTwoMarks_same_readout_on_active rectangleNormal rectangleBound rectangleRows
      rectangleAnchor rectangleBasis rectangleIdx rectangleIdx_mem rectangleBasis_keeps_row rectangleIdx_active
      rectangleIdx_cover rectangleShearBasis rectangleIdx rectangleIdx_mem rectangleShearBasis_keeps_row
      rectangleIdx_active rectangleIdx_cover ⟨x,hx⟩
    have hh := congrFun he rectangleLiteralActive
    change (S₀ x).1 rectangleLiteralActive = (S₁ x).1 rectangleLiteralActive at hh
    rw [h0,h1] at hh
    exact (by decide : (0 : ℤ) ≠ -1) hh
  exact ⟨hn,h0,h1⟩

end Rectangle

#print axioms raw_literal_covector_basis_sums_agree_for_two_original_marks
#print axioms raw_actual_coefficients_agree_on_span_not_all_vectors
#print axioms raw_literal_zero_complement_is_the_same_face_span
#print axioms raw_rectangle_actual_anchor_feasible
#print axioms raw_rectangle_sheared_complement_changes_ambient_projection
end RawChapter29LiteralBookCanonicalActiveLattice
