import CannasHarness.Chapter26AlgebraicCECartan

/-! Cannas §26.2, the real CE differential squares to zero for every real Lie
algebra. Distinct adjoint coordinate replacements commute, the collision is exactly
Lie Jacobi, and successive insertions then give the proof in every degree. -/

open Finset Function
open scoped BigOperators

namespace CannasHarness.Chapter26AlgebraicCE

variable {𝔤 : Type*} [LieRing 𝔤]

private def replaceBracket {k : ℕ} (x : 𝔤) (v : Fin k → 𝔤) (i : Fin k) :
    Fin k → 𝔤 :=
  update v i ⁅x, v i⁆

private theorem replaceBracket_twice_diag {k : ℕ} (x y : 𝔤) (v : Fin k → 𝔤) (i : Fin k) :
    replaceBracket y (replaceBracket x v i) i = update v i ⁅y, ⁅x, v i⁆⁆ := by
  simp [replaceBracket]

private theorem replaceBracket_twice_comm {k : ℕ} (x y : 𝔤) (v : Fin k → 𝔤)
    (i j : Fin k) (h : i ≠ j) :
    replaceBracket y (replaceBracket x v i) j =
      replaceBracket x (replaceBracket y v j) i := by
  simpa only [replaceBracket, update_of_ne h, update_of_ne h.symm] using
    update_comm h ⁅x, v i⁆ ⁅y, v j⁆ v

variable [LieAlgebra ℝ 𝔤]

/-- The actual adjoint action on alternating cochains is a Lie representation.
Off-diagonal finite-sum terms cancel pairwise. On the diagonal, the signed term
is minus the original cochain on the bracket with the Jacobi term. -/
theorem cartanAction_commutator (k : ℕ) (x y : 𝔤) (c : Cochain 𝔤 k) :
    cartanAction k x (cartanAction k y c) - cartanAction k y (cartanAction k x c) =
      cartanAction k ⁅x, y⁆ c := by
  apply AlternatingMap.ext
  intro v
  simp only [AlternatingMap.sub_apply, cartanAction_apply, Finset.sum_neg_distrib, neg_neg]
  change (∑ i : Fin k, ∑ j : Fin k, c (replaceBracket y (replaceBracket x v i) j)) -
    (∑ j : Fin k, ∑ i : Fin k, c (replaceBracket x (replaceBracket y v j) i)) =
      -(∑ i : Fin k, c (replaceBracket ⁅x, y⁆ v i))
  rw [show (∑ j : Fin k, ∑ i : Fin k, c (replaceBracket x (replaceBracket y v j) i)) =
      ∑ i : Fin k, ∑ j : Fin k, c (replaceBracket x (replaceBracket y v j) i) from
      Finset.sum_comm, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Fintype.sum_congr _ _ (fun i => ?_)
  rw [← Finset.sum_sub_distrib]
  calc
    _ = c (replaceBracket y (replaceBracket x v i) i) -
        c (replaceBracket x (replaceBracket y v i) i) := by
      apply Finset.sum_eq_single i
      · intro j _ hj
        rw [replaceBracket_twice_comm x y v i j hj.symm, sub_self]
      · simp
    _ = -c (replaceBracket ⁅x, y⁆ v i) := by
      rw [replaceBracket_twice_diag, replaceBracket_twice_diag, ← c.map_update_sub,
        replaceBracket, lie_lie, ← neg_sub, c.map_update_neg]

private theorem cartanAction_sub (k : ℕ) (x : 𝔤) (c d : Cochain 𝔤 k) :
    cartanAction k x (c - d) = cartanAction k x c - cartanAction k x d := by
  apply AlternatingMap.ext
  intro v
  simp only [cartanAction_apply, AlternatingMap.sub_apply, Finset.sum_sub_distrib]
  abel

private theorem cochain_ext_curry {k : ℕ} {c d : Cochain 𝔤 (k + 1)}
    (h : ∀ x, c.curryLeft x = d.curryLeft x) : c = d := by
  apply AlternatingMap.ext
  intro v
  simpa only [AlternatingMap.curryLeft_apply_apply, Matrix.vecCons, Fin.cons_self_tail]
    using congrArg (fun z : Cochain 𝔤 k => z (Fin.tail v)) (h (v 0))

/-- Lie action commutes with the differential. This calculation is in the
actual alternating maps and follows from insertion and the Lie representation. -/
theorem cartanAction_delta (k : ℕ) (x : 𝔤) (c : Cochain 𝔤 k) :
    cartanAction (k + 1) x (delta k c) = delta k (cartanAction k x c) := by
  induction k with
  | zero => simp [cartanAction]
  | succ k hk =>
    apply cochain_ext_curry
    intro y
    simp only [curry_cartanAction, curry_delta, cartanAction_sub, map_sub, hk]
    rw [← cartanAction_commutator (k + 1) x y c]
    abel

/-- Cannas's printed exercise, valid in all degrees, with no realization of
the Lie algebra as the tangent Lie algebra of a Lie group. -/
theorem original_delta_square (k : ℕ) (c : Cochain 𝔤 k) :
    delta (k + 1) (delta k c) = 0 := by
  induction k with
  | zero => simp
  | succ k hk =>
    apply cochain_ext_curry
    intro x
    rw [curry_delta, cartanAction_delta, curry_delta, map_sub, sub_sub_cancel, hk]
    simp

/-- The same identity as an equality of genuine real linear maps. -/
theorem original_delta_comp_delta (k : ℕ) :
    (delta (k + 1)).comp (delta k : Cochain 𝔤 k →ₗ[ℝ] Cochain 𝔤 (k + 1)) = 0 :=
  LinearMap.ext fun c => original_delta_square k c

end CannasHarness.Chapter26AlgebraicCE

#print axioms CannasHarness.Chapter26AlgebraicCE.cartanAction_commutator
#print axioms CannasHarness.Chapter26AlgebraicCE.cartanAction_delta
#print axioms CannasHarness.Chapter26AlgebraicCE.original_delta_square
#print axioms CannasHarness.Chapter26AlgebraicCE.original_delta_comp_delta
