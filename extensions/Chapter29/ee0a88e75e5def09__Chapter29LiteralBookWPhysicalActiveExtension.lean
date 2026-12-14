import CannasHarness.Chapter29LiteralBookWPhysicalAffineZero

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1650000
noncomputable section

open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookWPhysicalActiveExtension
open CannasHarness.Chapter29LiteralBookMarkActiveSlot
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookAdditiveFaceQuotient
open CannasHarness.Chapter29LiteralBookAddCircleGeometricPeriod
open CannasHarness.Chapter29LiteralBookWPhysicalNormal
open CannasHarness.Chapter29LiteralBookWPhysicalAffineZero

variable {K I : Type} (normal : I → K → ℤ) (bound : I → ℝ) (rows : Finset I)
local notation "D" => ↥rows
local notation "S" => (D → BookAddCircle)
local notation "Z" => BookWPhysicalLevel normal bound rows
local notation "R" => bookWPhysicalLevelRotation normal bound rows
local notation "βr" => bookWPhysicalNormalRow normal rows
local notation "b" => bookWPhysicalPhaseNormal normal rows

theorem bookWPhysicalLevelRotation_fix_iff (a : S) (w : Z) :
    R a w = w ↔ ∀ i : D, w.val i ≠ 0 → a i = 0 := by
  have hzero : (literalBookAddCircleGeometricHomeo (0 : BookAddCircle)).val = 1 := by
    change (literalBookAddCircleGeometricHomeo ((0 : ℝ) : BookAddCircle)).val = 1
    rw [literalBookAddCircleGeometricHomeo_real]
    exact bookSpherePoleCharacter_zero false
  constructor
  · intro h i hi
    have he := congrArg (fun x : Z => x.val i) h
    rw [bookWPhysicalLevelRotation_eq] at he
    apply (literalBookAddCircleGeometricHomeo).injective
    apply Subtype.ext
    apply mul_right_cancel₀ hi
    rw [he,hzero,one_mul]
  · intro h
    apply Subtype.ext
    funext i
    rw [bookWPhysicalLevelRotation_eq]
    by_cases hi : w.val i = 0
    · rw [hi,mul_zero]
    · rw [h i hi,hzero,one_mul]

variable (q : (K → ℝ) → ℝ)
local notation "A" => literalBookMarkActiveLabel normal bound rows q
local notation "bₐ" => literalBookActiveAddPhase normal bound rows q

/-- Insert actual active-coordinate phases and keep every other
physical coordinate unrotated. This is independent of a mark. -/
def bookWPhysicalActiveExtension (a : A → BookAddCircle) : S := by
  classical
  exact fun i => if h : q (βr i) = bound i.val then a ⟨i,h⟩ else 0

local notation "extA" => bookWPhysicalActiveExtension normal bound rows q

theorem bookWPhysicalActiveExtension_at (a : A → BookAddCircle) (i : A) :
    extA a i.val = a i := by
  classical
  unfold bookWPhysicalActiveExtension
  exact dif_pos i.property

theorem bookWPhysicalActiveExtension_inactive (a : A → BookAddCircle) (i : D)
    (hi : q (βr i) ≠ bound i.val) : extA a i = 0 := by
  classical
  unfold bookWPhysicalActiveExtension
  exact dif_neg hi

theorem bookWPhysicalActiveExtension_exists_of_support (a : S)
    (h : ∀ i : D, q (βr i) ≠ bound i.val → a i = 0) :
    ∃ x : A → BookAddCircle, extA x = a := by
  classical
  refine ⟨fun i => a i.val,?_⟩
  funext i
  by_cases hi : q (βr i) = bound i.val
  · exact bookWPhysicalActiveExtension_at normal bound rows q _ ⟨i,hi⟩
  · rw [bookWPhysicalActiveExtension_inactive normal bound rows q _ i hi,h i hi]

/-- On the actual full signed phase map, extension by the identity
is exactly the previously constructed signed active-row image. -/
theorem bookWPhysicalActiveExtension_normal (a : A → BookAddCircle) :
    b (extA a) = bₐ a := by
  classical
  letI : Fintype A := Fintype.ofFinite A
  let e : A ↪ D := ⟨Subtype.val,Subtype.val_injective⟩
  have hm : (Finset.univ : Finset A).map e =
      (Finset.univ : Finset D).filter (fun i => q (βr i) = bound i.val) := by
    ext i
    rw [Finset.mem_map,Finset.mem_filter]
    exact ⟨fun ⟨j,_,hj⟩ => ⟨Finset.mem_univ _,by
      rw [← hj]
      change q (fun k => (normal j.val.val k : ℝ)) = bound j.val.val
      exact j.property⟩,
      fun ⟨_,hi⟩ => ⟨⟨i,hi⟩,Finset.mem_univ _,rfl⟩⟩
  funext k
  rw [bookWPhysicalPhaseNormal_apply,literalBookActiveAddPhase_apply]
  calc
    (∑ i : D, normal i.val k • extA a i) =
        ∑ i ∈ (Finset.univ : Finset D).filter (fun i => q (βr i) = bound i.val), normal i.val k • extA a i := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : q (βr i) = bound i.val
      · rw [if_pos hi]
      · rw [if_neg hi,bookWPhysicalActiveExtension_inactive normal bound rows q a i hi,zsmul_zero]
    _ = ∑ j : A, normal j.val.val k • a j := by
      rw [← hm,Finset.sum_map]
      exact Finset.sum_congr rfl (fun j _ => by
        change normal j.val.val k • extA a j.val = _
        rw [bookWPhysicalActiveExtension_at])

#print axioms bookWPhysicalLevelRotation_fix_iff
#print axioms bookWPhysicalActiveExtension_at
#print axioms bookWPhysicalActiveExtension_inactive
#print axioms bookWPhysicalActiveExtension_exists_of_support
#print axioms bookWPhysicalActiveExtension_normal
end CannasHarness.Chapter29LiteralBookWPhysicalActiveExtension
