import CannasHarness.CodexAIGCChapter27SkewRangeSymplectic
import CannasHarness.CodexAIGCChapter27NormalFormParity
import Mathlib.Analysis.InnerProductSpace.Subspace

set_option autoImplicit false

namespace CannasHarness.Smooth.Ch27CanonicalNormalParity

open Ch27SkewNormalComplement Ch27SkewRangeSymplectic Ch27NormalFormParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- On the canonical image of the true infinitesimal generator, any
supplied signed congruence of the genuine restricted half-Hessian has
even ranks. This reduces to ambient skewness and infinitesimal
symplectic invariance, not unverified invertibility of normal data. -/
theorem even_ranks_of_canonical_skew_normal_image {p n : ℕ}
    (A : E →ₗ[ℝ] E) (Ω B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (hΩ : ∀ x y, Ω x y = -Ω y x) (hnd : ∀ x, (∀ y, Ω x y = 0) → x = 0)
    (hs : ∀ x y, Ω (A x) y + Ω x (A y) = 0)
    (ε : ℝ) (he : ε = 1 ∨ ε = -1) (hB : ∀ x y, B x y = ε * Ω (A x) y)
    (b : OrthonormalBasis (Fin p ⊕ Fin n) ℝ A.range)
    (C : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℝ)
    (hC : (2⁻¹ : ℝ) • Matrix.of (fun i j ↦ B (b i : E) (b j : E)) = C.transpose *
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℝ) * C) :
    Even p ∧ Even n := by
  let T : A.range →ₗ[ℝ] A.range := A.restrict (fun x _ ↦ ⟨x,rfl⟩)
  let J : A.range →ₗ[ℝ] A.range →ₗ[ℝ] ℝ := (Ω.comp A.range.subtype).compl₂ A.range.subtype
  let Q : A.range →ₗ[ℝ] A.range →ₗ[ℝ] ℝ := (B.comp A.range.subtype).compl₂ A.range.subtype
  exact even_ranks_of_normal_pairing_identity b T J Q (fun x y ↦ hA x y)
    (restricted_range_injective_of_inner_skew A hA) (fun x y ↦ hΩ x y)
    (fun x hx ↦ normal_range_pairing_nondegenerate A hA Ω hnd hs x hx) ε he
    (fun x y ↦ hB x y) C hC

end CannasHarness.Smooth.Ch27CanonicalNormalParity
