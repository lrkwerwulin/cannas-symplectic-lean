import CannasHarness.CodexAIGCChapter27NondegenerateDiagonal

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27CanonicalExistsSign

open Ch27NondegenerateDiagonal Ch27NormalSignSplit Ch27SignedCoordinateParity
  Ch27SkewNormalComplement Ch27SkewRangeSymplectic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The canonical image of the infinitesimal generator admits a genuine
signed linear splitting, with even ranks. Only the actual Hessian
identity, metric skewness and symplectic conditions are used; no
diagonalization or geometric normal form is assumed. -/
theorem exists_even_signed_splitting_on_generator_image
    (A : E →ₗ[ℝ] E) (Ω B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (hΩ : ∀ x y, Ω x y = -Ω y x) (hnd : ∀ x, (∀ y, Ω x y = 0) → x = 0)
    (hs : ∀ x y, Ω (A x) y + Ω x (A y) = 0)
    (ε : ℝ) (he : ε = 1 ∨ ε = -1) (hB : ∀ x y, B x y = ε * Ω (A x) y) :
    ∃ p n : ℕ, ∃ S : A.range ≃ₗ[ℝ] EuclideanSpace ℝ (Fin p) × EuclideanSpace ℝ (Fin n),
      Even p ∧ Even n ∧
        ∀ x : A.range, (2⁻¹ : ℝ) * B x x = ‖(S x).1‖ ^ 2 - ‖(S x).2‖ ^ 2 := by
  let T : A.range →ₗ[ℝ] A.range := A.restrict (fun x _ ↦ ⟨x,rfl⟩)
  let Q : LinearMap.BilinForm ℝ A.range := (B.comp A.range.subtype).compl₂ A.range.subtype
  have hQ : Q.IsSymm := by
    constructor
    intro x y
    change B (x : E) y = B (y : E) x
    rw [hB, hB, hΩ (A (y : E)) (x : E)]
    congr 1
    linarith [hs (x : E) (y : E)]
  have hε : ε ≠ 0 := by rcases he with rfl | rfl <;> norm_num
  have hsep (x : A.range) (hx : ∀ y : A.range, Q x y = 0) : x = 0 := by
    have ht : T x = 0 := normal_range_pairing_nondegenerate A hA Ω hnd hs (T x) (fun y ↦ by
      have hy := hx y
      change B (x : E) y = 0 at hy
      rw [hB] at hy
      exact (mul_eq_zero.mp hy).resolve_left hε)
    exact restricted_range_injective_of_inner_skew A hA (ht.trans (map_zero T).symm)
  obtain ⟨e,w,hw,hq⟩ := exists_diagonal_of_separating_symmetric Q hQ hsep
  obtain ⟨p,n,S,_,_,hS⟩ := exists_euclidean_split_of_diagonal e w hw
  have hm (x : A.range) : (2⁻¹ : ℝ) * B x x = ‖(S x).1‖ ^ 2 - ‖(S x).2‖ ^ 2 :=
    (hq x).trans (hS x)
  obtain ⟨hp,hn⟩ := even_ranks_of_canonical_signed_height A Ω B hA hΩ hnd hs ε he hB S hm
  exact ⟨p,n,S,hp,hn,hm⟩
end CannasHarness.Smooth.Ch27CanonicalExistsSign
