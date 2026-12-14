import CannasHarness.Chapter26AlgebraicPrintedCE

/-! The same differential with the literal two original indices, not a reindexed
variant: the summation is over actual strict pairs and all other slots stay in order. -/

open Finset Function
open scoped BigOperators

namespace CannasHarness.Chapter26AlgebraicCE

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- The two omissions are increasing and their exact image excludes precisely the
two original arguments. The later original slot has predecessor index after the first
removal. This checks the argument order in the printed evaluation. -/
theorem bookDeletion_is_sorted {n : ℕ} (a b : Fin (n + 2)) (h : a < b) :
    let hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) h)
    let keep : Fin n → Fin (n + 2) := fun j => a.succAbove ((b.pred hb).succAbove j)
    StrictMono keep ∧ ∀ i, (∃ j, keep j = i) ↔ i ≠ a ∧ i ≠ b := by
  let hb : b ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le a) h)
  have e : a.succAbove (b.pred hb) = b := Fin.succAbove_pred_of_lt a b h
  change StrictMono (a.succAbove ∘ (b.pred hb).succAbove) ∧ _
  refine ⟨(Fin.strictMono_succAbove a).comp (Fin.strictMono_succAbove _), ?_⟩
  intro i
  change (∃ j : Fin n, a.succAbove ((b.pred hb).succAbove j) = i) ↔ _
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨Fin.succAbove_ne _ _, fun h' => (Fin.succAbove_ne _ _)
      (Fin.succAbove_right_injective (h'.trans e.symm))⟩
  · rintro ⟨ha, hi⟩
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ha
    obtain ⟨t, ht⟩ := Fin.exists_succAbove_eq (show j ≠ b.pred hb from
      fun h' => hi ((congrArg a.succAbove h').trans e))
    exact ⟨t, congrArg a.succAbove ht⟩

/-- Evaluation at the literal source indices with exponent a+b, first argument
the actual bracket, and the remaining arguments still in their order. -/
theorem delta_succ_apply_original_indices (n : ℕ) (c : Cochain 𝔤 (n + 1))
    (v : Fin (n + 2) → 𝔤) :
    delta (n + 1) c v =
      ∑ i : Fin (n + 2), ∑ j ∈ Ioi i,
        if hj : j ≠ 0 then
          (-1 : ℝ) ^ ((i : ℕ) + (j : ℕ)) *
            c (Fin.cons ⁅v i, v j⁆ ((j.pred hj).removeNth (i.removeNth v)))
        else 0 := by
  rw [delta_succ_apply]
  conv_rhs => rw [Fin.sum_univ_castSucc]
  have hlast : Ioi (Fin.last (n + 1)) = ∅ := by
    ext j
    simp [not_lt_of_ge (Fin.le_last j)]
  rw [hlast, Finset.sum_empty, add_zero]
  refine Fintype.sum_congr _ _ (fun i => ?_)
  have e : (Ici i).map (Fin.succEmb (n + 1)) = Ioi i.castSucc := by
    ext j
    cases j using Fin.cases with
    | zero => simp [Fin.succ_ne_zero]
    | succ j => simp [Fin.castSucc_lt_iff_succ_le]
  rw [← e, Finset.sum_map]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [Fin.coe_succEmb, Fin.pred_succ, Fin.val_castSucc, Fin.val_succ, Nat.add_assoc]
  split
  · rfl
  · rename_i h
    exact (h (Fin.succ_ne_zero j)).elim

end CannasHarness.Chapter26AlgebraicCE

#print axioms CannasHarness.Chapter26AlgebraicCE.delta_succ_apply_original_indices
