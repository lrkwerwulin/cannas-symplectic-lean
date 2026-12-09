import CannasHarness.CodexAIGCChapter27SkewPositiveDet
import Mathlib.Analysis.InnerProductSpace.PiL2

set_option autoImplicit false
open Matrix

namespace CannasHarness.Smooth.Ch27SkewMatrixPositive

open Ch27SkewPositiveDet

/-- The actual matrix of a nonsingular real alternating form has positive
determinant. Use the Euclidean operator of the same matrix. -/
theorem det_pos_of_nonsingular_skew_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.transpose = -A) (hd : A.det ≠ 0) :
    0 < A.det := by
  let S : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι :=
    (Matrix.toEuclideanLin A).toContinuousLinearMap
  have he : S.det = A.det := by
    change (Matrix.toEuclideanLin A).det = A.det
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]
  have hs (x : EuclideanSpace ℝ ι) : inner ℝ (S x) x = 0 := by
    let y := WithLp.ofLp x
    have hh := Matrix.dotProduct_transpose_mulVec A y y
    rw [hA, Matrix.neg_mulVec, dotProduct_neg] at hh
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    change y ⬝ᵥ star (A *ᵥ y) = 0
    rw [star_trivial]
    linarith
  rw [← he]
  exact det_pos_of_inner_eq_zero S hs (he.symm ▸ hd)

end CannasHarness.Smooth.Ch27SkewMatrixPositive
