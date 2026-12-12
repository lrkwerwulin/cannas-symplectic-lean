import CannasHarness.Chapter26ActualHW20AffineKernelPullback

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 430000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Complex
open scoped InnerProductSpace ComplexConjugate
namespace CannasHomework20AffineIndependent
open CannasHarness.Smooth.Ch26HW20Hopf

variable {n : ℕ}
local notation "V" => EuclideanSpace ℂ (Fin (n+1))
local notation "W" => EuclideanSpace ℂ (Fin n)
local notation "IP" => inner ℂ

theorem raw_book_pivot_derivative (i : Fin (n+1)) (z u : V) (hi : z i ≠ 0) (j : Fin n) :
    let q : V → W := fun x => WithLp.toLp 2 (fun j : Fin n => x (i.succAbove j) / x i)
    (fderiv ℝ q z u) j =
      (u (i.succAbove j) * z i - z (i.succAbove j) * u i) / (z i)^2 := by
  let q : V → W := fun x => WithLp.toLp 2 (fun j : Fin n => x (i.succAbove j) / x i)
  have h : q = bookDehomog i := by
    funext x; ext j'
    exact (bookDehomog_apply i x j').symm
  change (fderiv ℝ q z u) j = _
  rw [h]
  exact fderiv_bookDehomog_real_eval i z u hi j

theorem raw_book_affine_kernel_and_form (i : Fin (n+1)) (z u v : V) (hi : z i ≠ 0) :
    let q : V → W := fun x => WithLp.toLp 2 (fun j : Fin n => x (i.succAbove j) / x i)
    let a := q z
    let d : ℂ := ((‖a‖^2+1 : ℝ) : ℂ)
    let U := fderiv ℝ q z u
    let T := fderiv ℝ q z v
    let K := IP U T / d - IP U a * IP a T / d^2
    (IP u v / ((‖z‖^2 : ℝ) : ℂ) - IP u z * IP z v / ((‖z‖^2 : ℝ) : ℂ)^2 = K) ∧
      homogeneousFS z ![u,v] = (K.im : ℂ) := by
  let q : V → W := fun x => WithLp.toLp 2 (fun j : Fin n => x (i.succAbove j) / x i)
  have h : q = bookDehomog i := by
    funext x; ext j
    exact (bookDehomog_apply i x j).symm
  change homogeneousKernel z u v =
      bookAffineFSKernel (q z) (fderiv ℝ q z u) (fderiv ℝ q z v) ∧
    homogeneousFS z ![u,v] =
      ((bookAffineFSKernel (q z) (fderiv ℝ q z u) (fderiv ℝ q z v)).im : ℂ)
  rw [h]
  exact ⟨bookDehomog_real_affine_kernel i z u v hi,homework20_2_actual_affine_FS_pullback i z u v hi⟩

#print axioms raw_book_pivot_derivative
#print axioms raw_book_affine_kernel_and_form
end CannasHomework20AffineIndependent
