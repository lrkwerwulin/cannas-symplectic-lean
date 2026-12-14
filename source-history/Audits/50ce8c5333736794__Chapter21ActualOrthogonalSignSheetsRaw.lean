import CannasHarness.Chapter21ActualOrthogonalSignSheets

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

open Set Topology Matrix
open scoped Matrix

namespace CannasHarness.RAW.Chapter21ActualOrthogonalSignSheets
open CannasHarness.Chapter21ActualOrthogonalSignSheets

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "O" => Matrix.orthogonalGroup ι ℝ
local notation "SO" => Matrix.specialOrthogonalGroup ι ℝ

theorem raw_actual_orthogonal_both_signed_sheets (i : ι) :
    IsClopen {Q : O | Q.val.det = 1} ∧ IsClopen {Q : O | Q.val.det = -1} ∧
    ∃ e : O ≃ₜ (SO ⊕ SO), (∀ Q : SO, (e.symm (Sum.inl Q)).val = Q.val) ∧
      (∀ Q : SO, (e.symm (Sum.inr Q)).val =
         diagonal (fun j => if j = i then (-1 : ℝ) else 1) * Q.val ∧
        (e.symm (Sum.inr Q)).val.det = -1) := by
  refine ⟨positiveSheet_clopen,negativeSheet_clopen,orthogonalSignHomeomorph i,fun _ => rfl,?_⟩
  intro Q
  refine ⟨rfl,?_⟩
  rw [orthogonalSignHomeomorph_right,leftReflection_det,includeSO_det]

theorem raw_actual_orthogonal_empty_index_negative_sheet [IsEmpty ι] :
    {Q : O | Q.val.det = -1} = ∅ :=
  negativeSheet_empty_of_isEmpty

#print axioms raw_actual_orthogonal_both_signed_sheets
#print axioms raw_actual_orthogonal_empty_index_negative_sheet

end CannasHarness.RAW.Chapter21ActualOrthogonalSignSheets
