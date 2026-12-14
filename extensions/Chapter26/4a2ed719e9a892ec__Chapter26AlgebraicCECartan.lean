import CannasHarness.Chapter26AlgebraicPrintedCE

/-! Insertion and the adjoint action, including the exact degree-by-degree Cartan
identity for the algebraic, trivial-coefficient differential. No manifold is used. -/

open Finset Function
open scoped BigOperators

namespace CannasHarness.Chapter26AlgebraicCE

private theorem removeNth_cons_succ {𝔤 : Type*} {n : ℕ} (p : Fin (n + 1)) (x : 𝔤)
    (v : Fin (n + 1) → 𝔤) :
    @Fin.removeNth (n + 1) (fun _ => 𝔤) p.succ (Fin.cons x v) = Fin.cons x (p.removeNth v) := by
  funext i
  cases i using Fin.cases with
  | zero => simp [Fin.removeNth_apply]
  | succ j => simp [Fin.removeNth_apply]

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

private theorem cochain_cons_cons_swap {n : ℕ} (c : Cochain 𝔤 (n + 2)) (x y : 𝔤)
    (v : Fin n → 𝔤) :
    c (Fin.cons x (Fin.cons y v)) = -c (Fin.cons y (Fin.cons x v)) := by
  rw [← c.map_swap (Fin.cons y (Fin.cons x v)) Fin.zero_ne_one]
  congr 1
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp
  · simp
  · have h₀ : k.succ.succ ≠ (0 : Fin (n + 2)) := Fin.succ_ne_zero _
    have h₁ : k.succ.succ ≠ (1 : Fin (n + 2)) := by
      intro h
      have hv := congrArg Fin.val h
      simp at hv
    simp [Equiv.swap_apply_of_ne_of_ne h₀ h₁]

/-- Splitting the original sum into pairs using, or not using, its initial argument. -/
theorem delta_cons (n : ℕ) (c : Cochain 𝔤 (n + 1)) (x : 𝔤) (v : Fin (n + 1) → 𝔤) :
    delta (n + 1) c (Fin.cons x v) =
      -(∑ j : Fin (n + 1), c (update v j ⁅x, v j⁆)) - delta n (c.curryLeft x) v := by
  rw [delta_succ_apply, Fin.sum_univ_succ]
  have h₀ : Ici (0 : Fin (n + 1)) = univ := by ext j; simp
  rw [h₀]
  simp only [Fin.val_zero, zero_add, Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ,
    Fin.removeNth_zero, Fin.tail_cons]
  have hhead :
      (∑ j : Fin (n + 1), (-1 : ℝ) ^ ((j : ℕ) + 1) *
          c (Fin.cons ⁅x, v j⁆ (j.removeNth v))) =
        -(∑ j : Fin (n + 1), c (update v j ⁅x, v j⁆)) := by
    rw [← Finset.sum_neg_distrib]
    refine Fintype.sum_congr _ _ (fun j => ?_)
    have e : c (update v j ⁅x, v j⁆) =
        (-1 : ℝ) ^ (j : ℕ) * c (Fin.cons ⁅x, v j⁆ (j.removeNth v)) := by
      rw [← Fin.insertNth_removeNth, AlternatingMap.map_insertNth]
      simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, Matrix.vecCons]
    rw [e, pow_succ]
    ring
  rw [hhead, sub_eq_add_neg]
  congr 1
  cases n with
  | zero => simp
  | succ n =>
    rw [delta_succ_apply, ← Finset.sum_neg_distrib]
    refine Fintype.sum_congr _ _ (fun i => ?_)
    rw [Fin.sum_Ici_succ, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    simp only [← Fin.succ_castSucc, Fin.cons_succ, removeNth_cons_succ, Fin.val_succ,
      AlternatingMap.curryLeft_apply_apply, Matrix.vecCons]
    rw [cochain_cons_cons_swap c ⁅v i.castSucc, v j.succ⁆ x]
    have hs : (i : ℕ) + 1 + ((j : ℕ) + 1) + 1 = ((i : ℕ) + (j : ℕ) + 1) + 2 := by
      omega
    rw [hs, pow_add, pow_two]
    ring

/-- The action of a Lie algebra element on trivial-coefficient cochains. Constructed by
Cartan's formula, then proved to be the negative sum of actual adjoint replacements. -/
noncomputable def cartanAction (k : ℕ) (x : 𝔤) (c : Cochain 𝔤 k) : Cochain 𝔤 k :=
  match k with
  | 0 => 0
  | n + 1 => (delta (n + 1) c).curryLeft x + delta n (c.curryLeft x)

@[simp] theorem cartanAction_zero (x : 𝔤) (c : Cochain 𝔤 0) : cartanAction 0 x c = 0 := rfl

theorem cartanAction_apply (k : ℕ) (x : 𝔤) (c : Cochain 𝔤 k) (v : Fin k → 𝔤) :
    cartanAction k x c v = -(∑ j : Fin k, c (update v j ⁅x, v j⁆)) := by
  cases k with
  | zero => simp
  | succ n =>
    change delta (n + 1) c (Fin.cons x v) + delta n (c.curryLeft x) v = _
    rw [delta_cons, sub_add_cancel]

theorem curry_delta (n : ℕ) (x : 𝔤) (c : Cochain 𝔤 (n + 1)) :
    (delta (n + 1) c).curryLeft x = cartanAction (n + 1) x c - delta n (c.curryLeft x) := by
  change _ = (delta (n + 1) c).curryLeft x + delta n (c.curryLeft x) -
    delta n (c.curryLeft x)
  rw [add_sub_cancel_right]

theorem curry_cartanAction (n : ℕ) (x y : 𝔤) (c : Cochain 𝔤 (n + 1)) :
    (cartanAction (n + 1) x c).curryLeft y =
      cartanAction n x (c.curryLeft y) - c.curryLeft ⁅x, y⁆ := by
  apply AlternatingMap.ext
  intro v
  simp only [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons, AlternatingMap.sub_apply,
    cartanAction_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, Fin.update_cons_zero,
    ← Fin.cons_update]
  abel

end CannasHarness.Chapter26AlgebraicCE

#print axioms CannasHarness.Chapter26AlgebraicCE.delta_cons
#print axioms CannasHarness.Chapter26AlgebraicCE.cartanAction_apply
#print axioms CannasHarness.Chapter26AlgebraicCE.curry_cartanAction
