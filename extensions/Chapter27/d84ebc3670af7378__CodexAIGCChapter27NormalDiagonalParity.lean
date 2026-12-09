import CannasHarness.CodexAIGCChapter27NormalSignSplit

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27NormalDiagonalParity

open scoped BigOperators
open Ch27NormalSignSplit Ch27SignedCoordinateParity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Given actual diagonal coordinates with nonzero real coefficients for
the half-Hessian on the generator image, their actual positive and
negative counts are even, without assuming any normalized splitting. -/
theorem even_counts_of_canonical_normal_diagonal {ι : Type*} [Fintype ι]
    (A : E →ₗ[ℝ] E) (Ω B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y))
    (hΩ : ∀ x y, Ω x y = -Ω y x) (hnd : ∀ x, (∀ y, Ω x y = 0) → x = 0)
    (hs : ∀ x y, Ω (A x) y + Ω x (A y) = 0)
    (ε : ℝ) (he : ε = 1 ∨ ε = -1) (hB : ∀ x y, B x y = ε * Ω (A x) y)
    (e : A.range ≃ₗ[ℝ] (ι → ℝ)) (w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    (hq : ∀ x : A.range, (2⁻¹ : ℝ) * B x x = ∑ i, w i * (e x i)^2) :
    Even (Nat.card {i : ι // 0 < w i}) ∧ Even (Nat.card {i : ι // w i < 0}) := by
  obtain ⟨p,n,S,⟨ep⟩,⟨en⟩,hS⟩ := exists_euclidean_split_of_diagonal e w hw
  have h := even_ranks_of_canonical_signed_height A Ω B hA hΩ hnd hs ε he hB S
    (fun x ↦ (hq x).trans (hS x))
  have hp : Nat.card {i : ι // 0 < w i} = p := by
    rw [← Nat.card_congr ep, Nat.card_fin]
  have hn : Nat.card {i : ι // w i < 0} = n := by
    rw [← Nat.card_congr en, Nat.card_fin]
  rwa [hp,hn]
end CannasHarness.Smooth.Ch27NormalDiagonalParity
