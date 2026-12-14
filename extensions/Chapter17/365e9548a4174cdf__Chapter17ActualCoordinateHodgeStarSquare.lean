import CannasHarness.Chapter17ActualCoordinateHodgeStar
import Mathlib.GroupTheory.Perm.Fin

/-! Exact square of the genuine coordinate Hodge star. Swapping the
two ordered determinant blocks is an actual power of the finite
coordinate rotation, including the zero-dimensional case. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1600000

noncomputable section
open Function
open scoped BigOperators

namespace CannasHarness.Ch17HodgeStar
open Ch17ScalarHodge
open Equiv.Perm

private theorem rotate_pow_val {d : ℕ} (i : Fin d) (k : ℕ) :
    ((finRotate d ^ k) i).val = (i.val + k) % d := by
  haveI : NeZero d := i.neZero
  induction k with
  | zero => simp [Nat.mod_eq_of_lt i.isLt]
  | succ k ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,finRotate_apply,Fin.add_def,Fin.val_mk,
      ih,Fin.val_one',← Nat.add_mod,Nat.add_assoc]

private theorem append_swap_via_rotate {X : Type*} {k l : ℕ}
    (u : Fin k → X) (v : Fin l → X) :
    Fin.append v u ∘ Fin.cast (Nat.add_comm k l) =
      Fin.append u v ∘ (finRotate (k+l) ^ k) := by
  funext i
  obtain ⟨j,hj⟩ : ∃ j : Fin (l+k), Fin.cast (Nat.add_comm l k) j = i :=
    ⟨Fin.cast (Nat.add_comm k l) i,by apply Fin.ext; rfl⟩
  subst i
  simp only [Function.comp_apply]
  have hc : Fin.cast (Nat.add_comm k l) (Fin.cast (Nat.add_comm l k) j) = j := by
    apply Fin.ext
    rfl
  rw [hc]
  refine Fin.addCases (m:=l) (n:=k) ?_ ?_ j
  · intro a
    rw [Fin.append_left]
    have hi : ((finRotate (k+l) ^ k)
        (Fin.cast (Nat.add_comm l k) (Fin.castAdd k a))) = Fin.natAdd k a := by
      apply Fin.ext
      rw [rotate_pow_val]
      change (a.val + k) % (k+l) = k + a.val
      have h := a.isLt
      rw [Nat.mod_eq_of_lt (show a.val+k < k+l by omega),Nat.add_comm]
    rw [hi,Fin.append_right]
  · intro a
    rw [Fin.append_right]
    have hi : ((finRotate (k+l) ^ k)
        (Fin.cast (Nat.add_comm l k) (Fin.natAdd l a))) = Fin.castAdd l a := by
      apply Fin.ext
      rw [rotate_pow_val]
      change (l + a.val + k) % (k+l) = a.val
      have h := a.isLt
      rw [show l + a.val + k = a.val + (k+l) by omega,Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hi,Fin.append_left]

variable {d k l : ℕ}

theorem orientedJoinedIndex_swapped_eq_block_rotation
    (h : k+l=d) (s : CoordSubset d k) (t : CoordSubset d l) :
    orientedJoinedIndex ((Nat.add_comm l k).trans h) t s =
      orientedJoinedIndex h s t ∘ (finRotate d ^ k) := by
  subst d
  exact append_swap_via_rotate (orderedCoordIndex s) (orderedCoordIndex t)

private theorem block_rotate_parity (k l : ℕ) :
    (-1 : ℝ)^((k+l-1)*k) = (-1 : ℝ)^(k*l) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [show m+1+l-1 = m+l by omega,
      show (m+l)*(m+1)=m*(m+1)+(m+1)*l by ring,pow_add,
      (Nat.even_mul_succ_self m).neg_one_pow,one_mul]

theorem real_sign_block_rotate (h : k+l=d) :
    (((Equiv.Perm.sign (finRotate d ^ k)) : ℤ) : ℝ) = (-1 : ℝ)^(k*l) := by
  subst d
  have hP : Equiv.Perm.sign (finRotate (k+l) ^ k) = (-1 : ℤˣ)^((k+l-1)*k) := by
    rw [map_pow,sign_finRotate,pow_mul]
  rw [hP,Units.val_pow_eq_pow_val,Units.coe_neg_one,Int.cast_pow,Int.cast_neg,Int.cast_one]
  exact block_rotate_parity k l

theorem orderedComplementOrientation_swap
    (h : k+l=d) (s : CoordSubset d k) :
    orderedComplementOrientation ((Nat.add_comm l k).trans h) (complementaryCoords h s) =
      (-1 : ℝ)^(k*l) * orderedComplementOrientation h s := by
  rw [orderedComplementOrientation,orderedComplementOrientation,complementaryCoords_twice,
    orientedJoinedIndex_swapped_eq_block_rotation h,
    allDegreeDet_eval,allDegreeDet_eval]
  let A : Matrix (Fin d) (Fin d) ℝ :=
    euclideanAxis ∘ orientedJoinedIndex h s (complementaryCoords h s)
  change (A.submatrix (finRotate d ^ k) id).det = (-1 : ℝ)^(k*l) * A.det
  rw [Matrix.det_permute,real_sign_block_rotate h]

theorem coordinateHodgeStar_square
    (h : k+l=d) (α : CoordAlt d k) :
    coordinateHodgeStar ((Nat.add_comm l k).trans h) (coordinateHodgeStar h α) =
      (-1 : ℝ)^(k*l) • α := by
  apply coordinateAlt_ext_ordered_frame
  intro s
  have he := coordinateHodgeStar_complement_readout ((Nat.add_comm l k).trans h)
    (coordinateHodgeStar h α) (complementaryCoords h s)
  rw [complementaryCoords_twice] at he
  rw [he,orderedComplementOrientation_swap,coordinateHodgeStar_complement_readout,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  rcases orderedComplementOrientation_unit h s with hs|hs <;> rw [hs] <;> ring

/-- The square formula as a literal equality of continuous operators. -/
theorem coordinateHodgeStar_square_operator (h : k+l=d) :
    (coordinateHodgeStar ((Nat.add_comm l k).trans h)).comp (coordinateHodgeStar h) =
      (-1 : ℝ)^(k*l) • ContinuousLinearMap.id ℝ (CoordAlt d k) := by
  ext α : 1
  exact coordinateHodgeStar_square h α

#print axioms orientedJoinedIndex_swapped_eq_block_rotation
#print axioms real_sign_block_rotate
#print axioms orderedComplementOrientation_swap
#print axioms coordinateHodgeStar_square
#print axioms coordinateHodgeStar_square_operator
end CannasHarness.Ch17HodgeStar
