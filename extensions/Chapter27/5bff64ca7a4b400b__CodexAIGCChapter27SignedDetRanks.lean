import CannasHarness.CodexAIGCChapter27SkewEvenDim

set_option autoImplicit false

namespace CannasHarness.Smooth.Ch27SignedDetRanks

open Ch27SkewEvenDim

/-- In even dimension a real signed-square form of positive determinant
has even positive and negative ranks. The basis change is actual matrix
congruence, not similarity or an asserted signature. -/
theorem even_ranks_of_signed_congruence {p n : ℕ}
    (B C : Matrix (Fin p ⊕ Fin n) (Fin p ⊕ Fin n) ℝ)
    (hd : 0 < B.det) (he : Even (p+n))
    (hB : B = C.transpose *
      Matrix.fromBlocks (1 : Matrix (Fin p) (Fin p) ℝ) 0 0 (-1 : Matrix (Fin n) (Fin n) ℝ) * C) :
    Even p ∧ Even n := by
  have hdB : B.det = C.det * (-1 : ℝ)^n * C.det := by
    rw [hB, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_neg, Matrix.det_one, mul_one,
      Fintype.card_fin]
  have hn : Even n := by
    rcases Nat.even_or_odd n with h | h
    · exact h
    · rw [hdB, h.neg_one_pow] at hd
      nlinarith [sq_nonneg C.det]
  have hp : Even p := by
    rcases Nat.even_or_odd p with h | h
    · exact h
    · exfalso
      exact (Nat.not_odd_iff_even.mpr hn) ((Nat.even_add'.mp he).mp h)
  exact ⟨hp,hn⟩

/-- In the normal coordinates of the Hamiltonian identity,
B(u,v)=ε ω(Au,v), the matrix identity is B=ε AᵀJ.
Either convention sign gives positive determinant. -/
theorem det_pos_of_normal_hamiltonian_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B J A : Matrix ι ι ℝ) (ε : ℝ) (hε : ε = 1 ∨ ε = -1)
    (hJ : J.transpose = -J) (hdJ : 0 < J.det) (hdA : 0 < A.det)
    (hB : B = ε • (A.transpose * J)) : 0 < B.det := by
  have hE := even_card_of_nonsingular_skew J hJ hdJ.ne'
  rw [hB, Matrix.det_smul, Matrix.det_mul, Matrix.det_transpose]
  have he : ε ^ Fintype.card ι = 1 := by
    rcases hε with rfl | rfl
    · exact one_pow _
    · exact hE.neg_one_pow
  rw [he,one_mul]
  exact mul_pos hdA hdJ

end CannasHarness.Smooth.Ch27SignedDetRanks
