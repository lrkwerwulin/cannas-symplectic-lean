import CannasHarness.CodexAIGCChapter27SignedHeightPolarization

set_option autoImplicit false

namespace CannasHarness.Smooth.Ch27SignedCoordinateParity

open scoped BigOperators
open Ch27CanonicalNormalParity Ch27SignedHeightPolarization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- An actual coordinate equivalence splitting the canonical normal
space into positive and negative Euclidean factors yields even ranks
from its diagonal half-Hessian identity. Neither the orthonormal
basis nor a signed matrix congruence is supplied by the caller. -/
theorem even_ranks_of_canonical_signed_height {p n : ℕ}
    (A : E →ₗ[ℝ] E) (Ω B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (hΩ : ∀ x y, Ω x y = -Ω y x) (hnd : ∀ x, (∀ y, Ω x y = 0) → x = 0)
    (hs : ∀ x y, Ω (A x) y + Ω x (A y) = 0)
    (ε : ℝ) (he : ε = 1 ∨ ε = -1) (hB : ∀ x y, B x y = ε * Ω (A x) y)
    (S : A.range ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n))
    (hq : ∀ x : A.range, (2⁻¹ : ℝ) * B x x = ‖(S x).1‖ ^ 2 - ‖(S x).2‖ ^ 2) :
    Even p ∧ Even n := by
  classical
  have hdim : Module.finrank ℝ A.range = p + n := by
    rw [S.finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin, finrank_euclideanSpace_fin]
  let b : OrthonormalBasis (Fin p ⊕ Fin n) ℝ A.range :=
    (stdOrthonormalBasis ℝ A.range).reindex ((finCongr hdim).trans finSumFinEquiv.symm)
  let Q : A.range →ₗ[ℝ] A.range →ₗ[ℝ] ℝ := (B.comp A.range.subtype).compl₂ A.range.subtype
  have hQ (x y : A.range) : Q x y = Q y x := by
    change B (x : E) y = B (y : E) x
    rw [hB, hB, hΩ (A (y : E)) (x : E)]
    congr 1
    linarith [hs (x : E) (y : E)]
  let L : A.range →ₗ[ℝ] ((Fin p ⊕ Fin n) → ℝ) :=
    { toFun := fun x ↦ Sum.elim (fun i ↦ (S x).1 i) (fun j ↦ (S x).2 j)
      map_add' := by
        intro x y
        ext k
        cases k <;> simp [PiLp.add_apply]
      map_smul' := by
        intro c x
        ext k
        cases k <;> simp [PiLp.smul_apply] }
  have hL (x : A.range) : (2⁻¹ : ℝ) * Q x x =
      ∑ k, (Sum.elim (fun _ : Fin p ↦ (1 : ℝ)) (fun _ : Fin n ↦ -1) k) * L x k ^ 2 := by
    change (2⁻¹ : ℝ) * B x x = _
    rw [hq, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type]
    simp only [L, Sum.elim_inl, Sum.elim_inr, LinearMap.coe_mk, AddHom.coe_mk, one_mul,
      neg_one_mul, Finset.sum_neg_distrib, sub_eq_add_neg]
  exact even_ranks_of_canonical_skew_normal_image A Ω B hA hΩ hnd hs ε he hB b _
    (matrix_congruence_of_signed_diagonal Q L b hQ hL)

end CannasHarness.Smooth.Ch27SignedCoordinateParity
