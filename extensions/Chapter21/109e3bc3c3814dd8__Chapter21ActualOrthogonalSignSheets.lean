import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Clopen
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
Cannas da Silva §21.2, PDF136 printed p.128 b003: the actual real
orthogonal group, including its orientation-reversing part. This file
proves the literal topological splitting, not a smooth atlas and not a
claim of connectedness of either determinant fiber.
-/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

noncomputable section
open Set Topology Matrix
open scoped Matrix

namespace CannasHarness.Chapter21ActualOrthogonalSignSheets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "O" => Matrix.orthogonalGroup ι ℝ
local notation "SO" => Matrix.specialOrthogonalGroup ι ℝ

/-- The determinant dichotomy in the original, full matrix subgroup. -/
theorem orthogonal_det_sign (Q : O) : Q.val.det = 1 ∨ Q.val.det = -1 := by
  have hQ := (mem_orthogonalGroup_iff' ι ℝ).mp Q.property
  have hsq : Q.val.det * Q.val.det = 1 := by
    simpa only [det_mul,det_transpose,det_one] using congrArg Matrix.det hQ
  have hz : (Q.val.det-1)*(Q.val.det+1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hz with h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

def positiveSheet : Set O := {Q | Q.val.det = 1}
def negativeSheet : Set O := {Q | Q.val.det = -1}

theorem negativeSheet_eq_compl : (negativeSheet : Set O) = positiveSheetᶜ := by
  ext Q
  change Q.val.det = -1 ↔ Q.val.det ≠ 1
  rcases orthogonal_det_sign Q with h | h <;> rw [h] <;> norm_num

private theorem orthogonalDet_cont : Continuous (fun Q : O => Q.val.det) :=
  continuous_subtype_val.matrix_det

theorem positiveSheet_clopen : IsClopen (positiveSheet : Set O) := by
  refine ⟨isClosed_eq orthogonalDet_cont continuous_const,?_⟩
  have hc : IsClosed (negativeSheet : Set O) := isClosed_eq orthogonalDet_cont continuous_const
  rw [negativeSheet_eq_compl] at hc
  simpa only [compl_compl] using hc.isOpen_compl

theorem negativeSheet_clopen : IsClopen (negativeSheet : Set O) := by
  rw [negativeSheet_eq_compl]
  exact positiveSheet_clopen.compl

/-- Reflection in the single actual coordinate indexed by i. -/
def reflectionDiagonal (i : ι) (j : ι) : ℝ := if j = i then -1 else 1

def reflectionMatrix (i : ι) : M := diagonal (reflectionDiagonal i)

omit [Fintype ι] in
theorem reflectionMatrix_transpose (i : ι) : (reflectionMatrix i)ᵀ = reflectionMatrix i := by
  simp [reflectionMatrix]

theorem reflectionMatrix_sq (i : ι) : reflectionMatrix i * reflectionMatrix i = 1 := by
  rw [reflectionMatrix,diagonal_mul_diagonal,← Matrix.diagonal_one]
  congr 1
  funext j
  by_cases h : j = i <;> norm_num [reflectionDiagonal,h]

theorem reflectionMatrix_det (i : ι) : (reflectionMatrix i).det = -1 := by
  rw [reflectionMatrix,det_diagonal,Finset.prod_eq_single i]
  · simp [reflectionDiagonal]
  · intro j _ hj
    simp [reflectionDiagonal,hj]
  · simp

def coordinateReflection (i : ι) : O :=
  ⟨reflectionMatrix i,(mem_orthogonalGroup_iff' ι ℝ).mpr (by
    rw [reflectionMatrix_transpose,reflectionMatrix_sq])⟩

theorem coordinateReflection_sq (i : ι) : coordinateReflection i * coordinateReflection i = 1 :=
  Subtype.ext (reflectionMatrix_sq i)

theorem leftReflection_det (i : ι) (Q : O) :
    (coordinateReflection i * Q).val.det = -Q.val.det := by
  change (reflectionMatrix i * Q.val).det = _
  rw [det_mul,reflectionMatrix_det,neg_one_mul]

theorem reflectionTwice (i : ι) (Q : O) :
    coordinateReflection i * (coordinateReflection i * Q) = Q := by
  rw [← mul_assoc,coordinateReflection_sq,one_mul]

def includeSO (Q : SO) : O :=
  ⟨Q.val,(mem_specialOrthogonalGroup_iff.mp Q.property).1⟩

theorem includeSO_det (Q : SO) : (includeSO Q).val.det = 1 :=
  (mem_specialOrthogonalGroup_iff.mp Q.property).2

def toSO (Q : O) (h : Q.val.det = 1) : SO :=
  ⟨Q.val,mem_specialOrthogonalGroup_iff.mpr ⟨Q.property,h⟩⟩

theorem negative_after_reflection_has_det_one (i : ι) (Q : O) (h : Q.val.det = -1) :
    (coordinateReflection i * Q).val.det = 1 := by
  rw [leftReflection_det,h,neg_neg]

private theorem negative_of_not_positive (Q : O) (h : Q.val.det ≠ 1) : Q.val.det = -1 :=
  (orthogonal_det_sign Q).resolve_left h

/-- The two sheets are labelled by the actual determinant sign. On the
negative sheet the coordinate reflection carries the matrix into SO(n). -/
def signedSplit (i : ι) (Q : O) : SO ⊕ SO :=
  if h : Q.val.det = 1 then Sum.inl (toSO Q h)
  else Sum.inr (toSO (coordinateReflection i * Q)
    (negative_after_reflection_has_det_one i Q (negative_of_not_positive Q h)))

def signedJoin (i : ι) : SO ⊕ SO → O :=
  Sum.elim includeSO (fun Q => coordinateReflection i * includeSO Q)

theorem signedSplit_positive (i : ι) (Q : O) (h : Q.val.det = 1) :
    signedSplit i Q = Sum.inl (toSO Q h) := by
  rw [signedSplit,dif_pos h]

theorem signedSplit_negative (i : ι) (Q : O) (h : Q.val.det = -1) :
    signedSplit i Q = Sum.inr (toSO (coordinateReflection i * Q)
      (negative_after_reflection_has_det_one i Q h)) := by
  have hn : Q.val.det ≠ 1 := by linarith
  rw [signedSplit,dif_neg hn]

theorem signedJoin_split (i : ι) (Q : O) : signedJoin i (signedSplit i Q) = Q := by
  rcases orthogonal_det_sign Q with h | h
  · rw [signedSplit_positive i Q h]
    rfl
  · rw [signedSplit_negative i Q h]
    change coordinateReflection i * (coordinateReflection i * Q) = Q
    exact reflectionTwice i Q

theorem signedSplit_join (i : ι) (P : SO ⊕ SO) : signedSplit i (signedJoin i P) = P := by
  cases P with
  | inl Q =>
    change signedSplit i (includeSO Q) = Sum.inl Q
    rw [signedSplit_positive i (includeSO Q) (includeSO_det Q)]
    rfl
  | inr Q =>
    change signedSplit i (coordinateReflection i * includeSO Q) = Sum.inr Q
    have hn : (coordinateReflection i * includeSO Q).val.det = -1 := by
      rw [leftReflection_det,includeSO_det]
    rw [signedSplit_negative i _ hn]
    apply congrArg Sum.inr
    apply Subtype.ext
    change (coordinateReflection i * (coordinateReflection i * includeSO Q)).val = Q.val
    rw [reflectionTwice]
    rfl

private theorem includeSO_continuous : Continuous (includeSO : SO → O) :=
  continuous_subtype_val.subtype_mk _

private theorem leftReflection_continuous (i : ι) :
    Continuous (fun Q : O => coordinateReflection i * Q) :=
  (continuous_const.mul continuous_subtype_val).subtype_mk _

theorem signedJoin_continuous (i : ι) : Continuous (signedJoin i) :=
  continuous_sumElim.mpr ⟨includeSO_continuous,(leftReflection_continuous i).comp includeSO_continuous⟩

private theorem signedSplit_cont_positive (i : ι) : ContinuousOn (signedSplit i) positiveSheet := by
  apply continuousOn_iff_continuous_restrict.mpr
  have h : Continuous (fun Q : (positiveSheet : Set O) => toSO Q.val Q.property) :=
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  apply (continuous_inl.comp h).congr
  intro Q
  exact (signedSplit_positive i Q.val Q.property).symm

private theorem signedSplit_cont_negative (i : ι) : ContinuousOn (signedSplit i) negativeSheet := by
  apply continuousOn_iff_continuous_restrict.mpr
  have h : Continuous (fun Q : (negativeSheet : Set O) =>
      toSO (coordinateReflection i * Q.val)
        (negative_after_reflection_has_det_one i Q.val Q.property)) :=
    (continuous_subtype_val.comp ((leftReflection_continuous i).comp
      continuous_subtype_val)).subtype_mk _
  apply (continuous_inr.comp h).congr
  intro Q
  exact (signedSplit_negative i Q.val Q.property).symm

theorem signedSplit_continuous (i : ι) : Continuous (signedSplit i) := by
  apply continuous_iff_continuousAt.mpr
  intro Q
  rcases orthogonal_det_sign Q with h | h
  · exact (signedSplit_cont_positive i Q h).continuousAt (positiveSheet_clopen.isOpen.mem_nhds h)
  · exact (signedSplit_cont_negative i Q h).continuousAt (negativeSheet_clopen.isOpen.mem_nhds h)

/-- For each actual coordinate, O(n) is homeomorphic to two literal
copies of SO(n), with inverse maps given by inclusion and reflection. -/
def orthogonalSignHomeomorph (i : ι) : O ≃ₜ (SO ⊕ SO) where
  toFun := signedSplit i
  invFun := signedJoin i
  left_inv := signedJoin_split i
  right_inv := signedSplit_join i
  continuous_toFun := signedSplit_continuous i
  continuous_invFun := signedJoin_continuous i

theorem orthogonalSignHomeomorph_left (i : ι) (Q : SO) :
    (orthogonalSignHomeomorph i).symm (Sum.inl Q) = includeSO Q := rfl

theorem orthogonalSignHomeomorph_right (i : ι) (Q : SO) :
    (orthogonalSignHomeomorph i).symm (Sum.inr Q) = coordinateReflection i * includeSO Q := rfl

/-- Dimension zero has no orientation-reversing sheet. -/
theorem negativeSheet_empty_of_isEmpty [IsEmpty ι] : (negativeSheet : Set O) = ∅ := by
  ext Q
  change Q.val.det = -1 ↔ False
  rw [det_isEmpty]
  norm_num

#print axioms orthogonal_det_sign
#print axioms positiveSheet_clopen
#print axioms negativeSheet_clopen
#print axioms reflectionMatrix_det
#print axioms coordinateReflection_sq
#print axioms leftReflection_det
#print axioms signedSplit_continuous
#print axioms orthogonalSignHomeomorph
#print axioms orthogonalSignHomeomorph_right
#print axioms negativeSheet_empty_of_isEmpty

end CannasHarness.Chapter21ActualOrthogonalSignSheets
