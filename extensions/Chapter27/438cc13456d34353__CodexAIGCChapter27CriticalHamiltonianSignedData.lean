import CannasHarness.CodexAIGCChapter27CanonicalExistsSign
import CannasHarness.CodexAIGCChapter27EvenRankFence

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27CriticalHamiltonianSignedData

open Ch27CanonicalExistsSign Ch27SkewNormalComplement Ch27EvenRankFence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Convert the actual continuous chart Hessian into exactly the
complement and continuous signed-coordinate data of the local
height-chart construction. The Hessian's kernel is derived, not
assumed. -/
theorem continuous_signed_data_of_hamiltonian_hessian
    (A : E →ₗ[ℝ] E) (Ω : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (hΩ : ∀ x y, Ω x y = -Ω y x) (hnd : ∀ x, (∀ y, Ω x y = 0) → x = 0)
    (hs : ∀ x y, Ω (A x) y + Ω x (A y) = 0)
    (ε : ℝ) (he : ε = 1 ∨ ε = -1) (hB : ∀ x y, B x y = ε * Ω (A x) y) :
    B.ker = A.ker ∧ IsCompl A.range B.ker ∧
      ∃ p n : ℕ, ∃ S : A.range ≃L[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n),
        (Subsingleton (EuclideanSpace ℝ (Fin p)) ∨ 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin p))) ∧
        (Subsingleton (EuclideanSpace ℝ (Fin n)) ∨ 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin n))) ∧
        ∀ x : A.range, (2⁻¹ : ℝ) * B x x = ‖(S x).1‖ ^ 2 - ‖(S x).2‖ ^ 2 := by
  have hε : ε ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hk : B.ker = A.ker := by
    ext x
    change B x = 0 ↔ A x = 0
    constructor
    · intro hx
      apply hnd (A x)
      intro y
      exact (mul_eq_zero.mp (by rw [← hB, hx]; rfl)).resolve_left hε
    · intro hx
      ext y
      rw [hB, hx, map_zero, LinearMap.zero_apply, mul_zero]
      rfl
  have hc : IsCompl A.range B.ker := hk.symm ▸ isCompl_range_ker_of_inner_skew A hA
  let Q := ε • (Ω.comp A)
  obtain ⟨p,n,S,hp,hn,hd⟩ := exists_even_signed_splitting_on_generator_image A Ω Q hA hΩ hnd hs ε he (fun _ _ ↦ rfl)
  refine ⟨hk,hc,p,n,S.toContinuousLinearEquiv,?_,?_,?_⟩
  · exact subsingleton_or_one_lt_rank_of_even_finrank _
      (by rwa [finrank_euclideanSpace_fin])
  · exact subsingleton_or_one_lt_rank_of_even_finrank _
      (by rwa [finrank_euclideanSpace_fin])
  · intro x
    rw [hB]
    exact hd x
end CannasHarness.Smooth.Ch27CriticalHamiltonianSignedData
