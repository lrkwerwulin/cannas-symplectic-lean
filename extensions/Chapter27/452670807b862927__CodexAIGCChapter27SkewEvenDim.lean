import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

namespace CannasHarness.Smooth.Ch27SkewEvenDim

/-- The rank of an invertible real alternating form is even, using its
actual coordinate matrix and invariance of the determinant by transpose. -/
theorem even_card_of_nonsingular_skew {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (hd : A.det ≠ 0) :
    Even (Fintype.card ι) := by
  rcases Nat.even_or_odd (Fintype.card ι) with h | h
  · exact h
  · exfalso
    have he : A.det = -A.det := calc
      A.det = A.transpose.det := (Matrix.det_transpose _).symm
      _ = ((-A).det) := congrArg Matrix.det hA
      _ = -A.det := by rw [Matrix.det_neg, h.neg_one_pow, neg_one_mul]
    exact hd (by linarith)

end CannasHarness.Smooth.Ch27SkewEvenDim
