import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Determinant

noncomputable section

namespace CannasHarness.Chapter27SkewInvariantParity

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An injective real skew-adjoint endomorphism can exist only in even dimension. -/
theorem even_finrank_of_skew_injective (J : E →ₗ[ℝ] E)
    (hj : Function.Injective J) (hskew : ∀ u v, ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ) :
    Even (Module.finrank ℝ E) := by
  classical
  let b := stdOrthonormalBasis ℝ E
  let A := LinearMap.toMatrix b.toBasis b.toBasis J
  have hentry (i j : Fin (Module.finrank ℝ E)) : A i j = ⟪b i, J (b j)⟫_ℝ := by
    simp only [A, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply]
  have ht : A.transpose = -A := by
    ext i j
    change A j i = -A i j
    rw [hentry i j, hentry j i, real_inner_comm (J (b i)), hskew]
  have hdet : A.det ≠ 0 := by
    rw [LinearMap.det_toMatrix]
    exact fun h ↦ (LinearMap.det_eq_zero_iff_ker_ne_bot.mp h) (LinearMap.ker_eq_bot.mpr hj)
  by_contra he
  have ho := Nat.not_even_iff_odd.mp he
  have hd : A.det = - A.det := by
    have hr := Matrix.det_transpose A
    rw [ht, Matrix.det_neg, Fintype.card_fin, ho.neg_one_pow, neg_one_mul] at hr
    exact hr.symm
  exact hdet (by linarith)

/-- The same determinant argument applies to any invariant subspace. -/
theorem even_finrank_invariant (J : E →ₗ[ℝ] E)
    (hj : Function.Injective J) (hskew : ∀ u v, ⟪J u, v⟫_ℝ = -⟪u, J v⟫_ℝ)
    (V : Submodule ℝ E) (hV : ∀ ⦃x : E⦄, x ∈ V → J x ∈ V) :
    Even (Module.finrank ℝ V) := by
  apply even_finrank_of_skew_injective (J.restrict hV)
  · intro u v huv
    apply Subtype.ext
    apply hj
    exact congrArg Subtype.val huv
  · intro u v
    exact hskew u v

end CannasHarness.Chapter27SkewInvariantParity
