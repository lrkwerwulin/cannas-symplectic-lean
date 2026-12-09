import CannasHarness.CodexAIGCChapter27SignedDetRanks
import CannasHarness.CodexAIGCChapter27SkewMatrixPositive

set_option autoImplicit false

namespace CannasHarness.Smooth.Ch27HamiltonianSignedRankMatrix

open Ch27SkewEvenDim Ch27SignedDetRanks Ch27SkewMatrixPositive

/-- Matrix-level parity for the normal Hamiltonian Hessian. The
alternating form and generator must be nonsingular and skew in a common
orthonormal coordinate system. The signed normal form is a congruence
of the half-Hessian, as in the chart formula. -/
theorem even_ranks_of_hamiltonian_normal_factorization {p n : ℕ}
    (B J A C : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℝ)
    (hJ : J.transpose = -J) (hj : J.det ≠ 0)
    (hA : A.transpose = -A) (ha : A.det ≠ 0)
    (ε : ℝ) (he : ε = 1 ∨ ε = -1) (hB : B = ε • (A.transpose * J))
    (hmodel : (2⁻¹ : ℝ) • B = C.transpose *
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℝ) * C) :
    Even p ∧ Even n := by
  have hd : 0 < B.det :=
    det_pos_of_normal_hamiltonian_matrix B J A ε he hJ
      (det_pos_of_nonsingular_skew_matrix J hJ hj)
      (det_pos_of_nonsingular_skew_matrix A hA ha) hB
  have hhalf : 0 < ((2⁻¹ : ℝ) • B).det := by
    rw [Matrix.det_smul]
    positivity
  have heven : Even (p+n) := by
    simpa only [Fintype.card_sum, Fintype.card_fin] using even_card_of_nonsingular_skew J hJ hj
  exact even_ranks_of_signed_congruence _ C hhalf heven hmodel

end CannasHarness.Smooth.Ch27HamiltonianSignedRankMatrix
