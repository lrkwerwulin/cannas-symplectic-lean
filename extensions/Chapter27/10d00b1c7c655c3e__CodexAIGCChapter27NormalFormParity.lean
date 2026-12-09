import CannasHarness.CodexAIGCChapter27OrthonormalGenerator
import CannasHarness.CodexAIGCChapter27AlternatingMatrix
import CannasHarness.CodexAIGCChapter27HessianFactorMatrix
import CannasHarness.CodexAIGCChapter27HamiltonianSignedRankMatrix

set_option autoImplicit false

namespace CannasHarness.Smooth.Ch27NormalFormParity

open Ch27OrthonormalGenerator Ch27AlternatingMatrix Ch27HessianFactorMatrix
open Ch27HamiltonianSignedRankMatrix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- From an actual skew generator, nonsingular alternating form, and
the Hamiltonian pairing identity on the normal space, any supplied
signed-square congruence in the same coordinates has even ranks. -/
theorem even_ranks_of_normal_pairing_identity {p n : ℕ}
    (b : OrthonormalBasis (Fin p ⊕ Fin n) ℝ E)
    (A : E →ₗ[ℝ] E) (Ω B : E →ₗ[ℝ] E →ₗ[ℝ] ℝ)
    (hA : ∀ x y, inner ℝ (A x) y = -inner ℝ x (A y)) (hi : Function.Injective A)
    (hΩ : ∀ x y, Ω x y = -Ω y x) (hnd : ∀ x, (∀ y, Ω x y = 0) → x = 0)
    (ε : ℝ) (he : ε = 1 ∨ ε = -1) (hB : ∀ x y, B x y = ε * Ω (A x) y)
    (C : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℝ)
    (hC : (2⁻¹ : ℝ) • Matrix.of (fun i j ↦ B (b i) (b j)) = C.transpose *
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℝ) * C) :
    Even p ∧ Even n := by
  have hA' := skew_and_det_ne_zero_toMatrix b A hA hi
  have hJ := alternating_matrix_skew_nonsingular b.toBasis Ω hΩ hnd
  exact even_ranks_of_hamiltonian_normal_factorization _ _ _ C hJ.1 hJ.2 hA'.1 hA'.2 ε he
    (matrix_factor_of_pairing_identity b.toBasis A Ω B ε hB) hC

end CannasHarness.Smooth.Ch27NormalFormParity
