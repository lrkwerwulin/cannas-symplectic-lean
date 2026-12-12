import CannasHarness.Chapter26ActualHW20HomogeneousGauge

/-! Original affine Fubini--Study kernel under actual dehomogenization,
with the normalization and conjugated slot recorded before passing to the
imaginary part. No projective atlas or sphere restriction is rebuilt. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex
open scoped InnerProductSpace ComplexConjugate Matrix
namespace CannasHarness.Smooth.Ch26HW20Hopf

variable {n : ℕ}
local notation "E" => EuclideanSpace ℂ (Fin (n+1))
local notation "A" => EuclideanSpace ℂ (Fin n)
local notation "IP" => inner ℂ

theorem bookPivotInner_split (i : Fin (n+1)) (u v : E) :
    IP u v = conj (u i) * v i + IP (bookPivotDrop i u) (bookPivotDrop i v) := by
  rw [EuclideanSpace.inner_eq_star_dotProduct,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct,Pi.star_apply,Complex.star_def]
  rw [Fin.sum_univ_succAbove _ i]
  change v i * conj (u i) + (∑ j : Fin n, v (i.succAbove j) * conj (u (i.succAbove j))) =
    conj (u i) * v i + (∑ j : Fin n, v (i.succAbove j) * conj (u (i.succAbove j)))
  rw [mul_comm (v i)]

def bookAffineFSDen (z : A) : ℝ := bookSquareNorm z + 1

/-- The same affine Hermitian coefficients as the original i/2
normalization with potential log(1+||w||^2). -/
def bookAffineFSKernel (z u v : A) : ℂ :=
  IP u v / (bookAffineFSDen z : ℂ) -
    IP u z * IP z v / (bookAffineFSDen z : ℂ)^2

theorem bookPivotBookFSDen (i : Fin (n+1)) (b : E) (hb : b i = 1) :
    bookSquareNorm b = bookAffineFSDen (bookPivotDrop i b) := by
  have h := bookPivotInner_split i b b
  rw [hb,map_one,one_mul] at h
  have hr : (IP b b).re = 1 + (IP (bookPivotDrop i b) (bookPivotDrop i b)).re := by
    rw [h,Complex.add_re,Complex.one_re]
  have h0 : (IP b b).re = ‖b‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) b
  have h1 : (IP (bookPivotDrop i b) (bookPivotDrop i b)).re =
      ‖bookPivotDrop i b‖^2 := inner_self_eq_norm_sq (𝕜 := ℂ) (bookPivotDrop i b)
  rw [h0,h1] at hr
  change ‖b‖^2 = ‖bookPivotDrop i b‖^2 + 1
  exact hr.trans (add_comm _ _)

theorem homogeneousKernel_at_normalized_pivot (i : Fin (n+1)) (b u v : E)
    (hb : b i = 1) (hu : u i = 0) (hv : v i = 0) :
    homogeneousKernel b u v =
      bookAffineFSKernel (bookPivotDrop i b) (bookPivotDrop i u) (bookPivotDrop i v) := by
  unfold homogeneousKernel bookAffineFSKernel
  rw [bookPivotBookFSDen i b hb,bookPivotInner_split i u v,
    bookPivotInner_split i u b,bookPivotInner_split i b v,hu,hv]
  simp

/-- For every pivot and every real tangent pair, the actual real Fréchet
derivative pulls back the original *complex Hermitian kernel* exactly.
In particular no scale or conjugate factor is suppressed. -/
theorem bookDehomog_real_affine_kernel (i : Fin (n+1)) (z u v : E) (hi : z i ≠ 0) :
    homogeneousKernel z u v =
      bookAffineFSKernel (bookDehomog i z) (fderiv ℝ (bookDehomog i) z u)
        (fderiv ℝ (bookDehomog i) z v) := by
  rw [fderiv_bookDehomog_real i z hi]
  change homogeneousKernel z u v =
    bookAffineFSKernel (bookPivotDrop i (bookPivotNormalize i z))
      (bookPivotDrop i (bookPivotNormalizeD i z u))
      (bookPivotDrop i (bookPivotNormalizeD i z v))
  rw [← homogeneousKernel_at_normalized_pivot i _ _ _
    (bookPivotNormalize_pivot i z hi) (bookPivotNormalizeD_zero_pivot i z u hi)
    (bookPivotNormalizeD_zero_pivot i z v hi)]
  exact (homogeneousKernel_normalized_jet i z u v hi).symm

theorem homework20_2_actual_affine_FS_pullback (i : Fin (n+1)) (z u v : E) (hi : z i ≠ 0) :
    homogeneousFS z ![u,v] =
      ((bookAffineFSKernel (bookDehomog i z) (fderiv ℝ (bookDehomog i) z u)
        (fderiv ℝ (bookDehomog i) z v)).im : ℂ) := by
  rw [homogeneousFS_eval z u v (pivot_ne_zero_ambient i z hi),
    bookDehomog_real_affine_kernel i z u v hi]

theorem actual_affine_kernel_agrees_on_pivots (i j : Fin (n+1)) (z u v : E)
    (hi : z i ≠ 0) (hj : z j ≠ 0) :
    bookAffineFSKernel (bookDehomog i z) (fderiv ℝ (bookDehomog i) z u)
        (fderiv ℝ (bookDehomog i) z v) =
      bookAffineFSKernel (bookDehomog j z) (fderiv ℝ (bookDehomog j) z u)
        (fderiv ℝ (bookDehomog j) z v) :=
  (bookDehomog_real_affine_kernel i z u v hi).symm.trans (bookDehomog_real_affine_kernel j z u v hj)

#print axioms actual_affine_kernel_agrees_on_pivots
#print axioms bookPivotInner_split
#print axioms bookPivotBookFSDen
#print axioms homogeneousKernel_at_normalized_pivot
#print axioms bookDehomog_real_affine_kernel
#print axioms homework20_2_actual_affine_FS_pullback
end CannasHarness.Smooth.Ch26HW20Hopf
