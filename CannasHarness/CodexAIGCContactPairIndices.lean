import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Order.Interval.Finset.Fin

/-! Finite reindexing for the double insertion formula for a wedge by a two-form. -/

set_option autoImplicit false
open scoped BigOperators

namespace CannasHarness.Smooth

/-- Consecutive positions of the two vectors in one symplectic pair. -/
def ch10PairSlot {n : ℕ} (k : Fin n) (t : Fin 2) : Fin (2 * n) :=
  ⟨2 * k.val + t.val, by omega⟩

/-- In the double insertion formula, pivots are indexed by the first of an
adjacent pair (the second element is represented by its predecessor). -/
def ch10PairPivot {n : ℕ} (k : Fin (n + 1)) : Fin (2 * n + 1) :=
  ⟨2 * k.val, by omega⟩

@[simp] theorem ch10PairPivot_castSucc {n : ℕ} (k : Fin (n + 1)) :
    (ch10PairPivot k).castSucc = ch10PairSlot k 0 := by
  apply Fin.ext
  rfl

@[simp] theorem ch10PairPivot_succ {n : ℕ} (k : Fin (n + 1)) :
    (ch10PairPivot k).succ = ch10PairSlot k 1 := by
  apply Fin.ext
  rfl

/-- Under the upper-triangular index convention of double uncurrying,
the two arguments belong to the same adjacent pair exactly on the even diagonal. -/
theorem ch10Pair_sameBlock_iff {n : ℕ} (i j : Fin (2 * n + 1)) (hij : i ≤ j) :
    i.val / 2 = j.succ.val / 2 ↔ i = j ∧ i.val % 2 = 0 := by
  change i.val / 2 = (j.val + 1) / 2 ↔ i = j ∧ i.val % 2 = 0
  have h : i.val ≤ j.val := hij
  rw [← Fin.val_inj]
  omega

/-- Dropping the adjacent positions `i`, `i+1` preserves the integer
position below them and adds two above them. -/
theorem ch10Pair_delete_val {n : ℕ} (i : Fin (2 * n + 1)) (u : Fin (2 * n)) :
    (i.castSucc.succAbove (i.succAbove u)).val =
      if u.val < i.val then u.val else u.val + 2 := by
  by_cases h : u.val < i.val
  · have h₁ : u.castSucc < i := h
    rw [if_pos h, Fin.succAbove_of_castSucc_lt _ _ h₁]
    have h₂ : u.castSucc.castSucc < i.castSucc := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h₂]
    rfl
  · have h₁ : i ≤ u.castSucc := by exact Nat.le_of_not_gt h
    rw [if_neg h, Fin.succAbove_of_le_castSucc _ _ h₁]
    have h₂ : i.castSucc ≤ u.succ.castSucc := by
      change i.val ≤ u.val + 1
      omega
    rw [Fin.succAbove_of_le_castSucc _ _ h₂]
    rfl

/-- Dropping an adjacent even-odd pair is exactly reindexing the remaining
pair labels by `Fin.succAbove`, without changing either slot. -/
theorem ch10Pair_delete_pairSlot {n : ℕ} (k : Fin (n + 1)) (l : Fin n) (t : Fin 2) :
    (ch10PairPivot k).castSucc.succAbove
        ((ch10PairPivot k).succAbove (ch10PairSlot l t)) =
      ch10PairSlot (k.succAbove l) t := by
  apply Fin.ext
  rw [ch10Pair_delete_val]
  by_cases h : l.val < k.val
  · have hh : (ch10PairSlot l t).val < (ch10PairPivot k).val := by
      change 2 * l.val + t.val < 2 * k.val
      omega
    rw [if_pos hh, Fin.succAbove_of_castSucc_lt _ _ (show l.castSucc < k from h)]
    rfl
  · have hh : ¬ (ch10PairSlot l t).val < (ch10PairPivot k).val := by
      change ¬ 2 * l.val + t.val < 2 * k.val
      omega
    rw [if_neg hh, Fin.succAbove_of_le_castSucc _ _ (show k ≤ l.castSucc from Nat.le_of_not_gt h)]
    change 2 * l.val + t.val + 2 = 2 * (l.val + 1) + t.val
    omega

/-- Tuple version matching the two `removeNth` calls in Mathlib's double
insertion expansion. -/
theorem ch10Pair_removeNth_pairSlot {V : Type*} {n : ℕ}
    (k : Fin (n + 1)) (v : Fin (2 * n + 2) → V) (l : Fin n) (t : Fin 2) :
    ((ch10PairPivot k).removeNth ((ch10PairPivot k).castSucc.removeNth v))
      (ch10PairSlot l t) = v (ch10PairSlot (k.succAbove l) t) := by
  change v ((ch10PairPivot k).castSucc.succAbove
    ((ch10PairPivot k).succAbove (ch10PairSlot l t))) = _
  rw [ch10Pair_delete_pairSlot]


/-- Pair label of an interleaved position. -/
def ch10PairLabel {n : ℕ} (u : Fin (2 * n)) : Fin n :=
  ⟨u.val / 2, by omega⟩

/-- Even or odd position within a pair. -/
def ch10PairBit {n : ℕ} (u : Fin (2 * n)) : Fin 2 :=
  ⟨u.val % 2, by omega⟩

@[simp] theorem ch10PairLabel_slot {n : ℕ} (l : Fin n) (t : Fin 2) :
    ch10PairLabel (ch10PairSlot l t) = l := by
  apply Fin.ext
  change (2 * l.val + t.val) / 2 = l.val
  omega

@[simp] theorem ch10PairBit_slot {n : ℕ} (l : Fin n) (t : Fin 2) :
    ch10PairBit (ch10PairSlot l t) = t := by
  apply Fin.ext
  change (2 * l.val + t.val) % 2 = t.val
  omega

@[simp] theorem ch10PairSlot_label_bit {n : ℕ} (u : Fin (2 * n)) :
    ch10PairSlot (ch10PairLabel u) (ch10PairBit u) = u := by
  apply Fin.ext
  change 2 * (u.val / 2) + u.val % 2 = u.val
  omega

/-- The deletion commutes with the label and bit description of all the
surviving positions, not just a supplied pair slot. -/
theorem ch10Pair_removeNth_normalize {V : Type*} {n : ℕ}
    (k : Fin (n + 1)) (v : Fin (2 * n + 2) → V) (u : Fin (2 * n)) :
    ((ch10PairPivot k).removeNth ((ch10PairPivot k).castSucc.removeNth v)) u =
      v (ch10PairSlot (k.succAbove (ch10PairLabel u)) (ch10PairBit u)) := by
  have h := ch10Pair_removeNth_pairSlot k v (ch10PairLabel u) (ch10PairBit u)
  rwa [ch10PairSlot_label_bit] at h

/-- The diagonal sign of the double insertion formula is always positive. -/
theorem ch10Pair_sign_diag (i : ℕ) : (-1 : ℤ) ^ (i + i) = 1 := by
  have h : i + i = 2 * i := by omega
  rw [h, pow_mul]
  simp

/-- A triangular sum supported only on indices in the same adjacent block
is exactly the unrestricted sum over the adjacent matching. -/
theorem ch10Pair_sum_collapse {A : Type*} [AddCommMonoid A] {n : ℕ}
    (g : Fin (2 * n + 1) → Fin (2 * n + 1) → A)
    (hzero : ∀ i j, i ≤ j → i.val / 2 ≠ j.succ.val / 2 → g i j = 0) :
    (∑ i, ∑ j ∈ Finset.Ici i, g i j) =
      ∑ k : Fin (n + 1), g (ch10PairPivot k) (ch10PairPivot k) := by
  classical
  have hi (i : Fin (2 * n + 1)) (h : i.val % 2 = 0) :
      (∑ j ∈ Finset.Ici i, g i j) = g i i := by
    apply Finset.sum_eq_single i
    · intro j hj hji
      have hij := Finset.mem_Ici.mp hj
      exact hzero i j hij fun hs => hji ((ch10Pair_sameBlock_iff i j hij).mp hs).1.symm
    · simp
  have hz (i : Fin (2 * n + 1)) (h : i.val % 2 ≠ 0) :
      (∑ j ∈ Finset.Ici i, g i j) = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hij := Finset.mem_Ici.mp hj
    exact hzero i j hij fun hs => h ((ch10Pair_sameBlock_iff i j hij).mp hs).2
  let evens := (Finset.univ : Finset (Fin (2 * n + 1))).filter (fun i => i.val % 2 = 0)
  calc
    _ = ∑ i ∈ evens, ∑ j ∈ Finset.Ici i, g i j := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro i _ hi'
      exact hz i (by simpa [evens] using hi')
    _ = ∑ i ∈ evens, g i i := by
      apply Finset.sum_congr rfl
      intro i ih
      exact hi i (Finset.mem_filter.mp ih).2
    _ = _ := by
      symm
      apply Finset.sum_bij (fun k _ => ch10PairPivot k)
      · intro k hk
        simp only [evens, Finset.mem_filter, Finset.mem_univ, true_and]
        change (2 * k.val) % 2 = 0
        omega
      · intro k _ l _ h
        have hv := congrArg Fin.val h
        change 2 * k.val = 2 * l.val at hv
        apply Fin.ext
        omega
      · intro i hi'
        have hev := (Finset.mem_filter.mp hi').2
        let k : Fin (n + 1) := ⟨i.val / 2, by omega⟩
        refine ⟨k, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        change 2 * (i.val / 2) = i.val
        omega
      · intros
        rfl

#print axioms ch10Pair_removeNth_normalize
#print axioms ch10Pair_sign_diag
#print axioms ch10Pair_sum_collapse

#print axioms ch10Pair_sameBlock_iff
#print axioms ch10Pair_delete_val
#print axioms ch10Pair_delete_pairSlot
#print axioms ch10Pair_removeNth_pairSlot

end CannasHarness.Smooth
