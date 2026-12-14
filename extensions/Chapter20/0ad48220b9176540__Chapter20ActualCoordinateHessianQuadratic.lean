import CannasHarness.Chapter20ActualCoordinateHessianPartials
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! The book's actual double sum in its original coordinates, including
mixed arguments and basis independence. The quadratic form is evidenced
by its intrinsic symmetric bilinear Hessian and polarization law. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Module Function
open scoped ContDiff BigOperators
namespace CannasHarness.Smooth.Ch20CoordinateHessian

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq ι] in
theorem actual_basis_double_bilinear (b : Basis ι ℝ E) (A : E →L[ℝ] E →L[ℝ] ℝ)
    (u v : E) :
    A u v = ∑ i : ι, ∑ j : ι, A (b i) (b j) * b.repr u i * b.repr v j := by
  have hl : A u v = ∑ i : ι, b.repr u i * A (b i) v := by
    calc
      A u v = A (∑ i : ι, b.repr u i • b i) v := by rw [b.sum_repr]
      _ = _ := by
        simp only [map_sum,map_smul,sum_apply,_root_.smul_apply,smul_eq_mul]
  have hr (i : ι) : A (b i) v = ∑ j : ι, b.repr v j * A (b i) (b j) := by
    calc
      A (b i) v = A (b i) (∑ j : ι, b.repr v j • b j) := by rw [b.sum_repr]
      _ = _ := by simp only [map_sum,map_smul,smul_eq_mul]
  rw [hl]
  apply Finset.sum_congr rfl
  intro i _
  rw [hr i,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

def printedCoordinateHessian (b : Basis ι ℝ E) (F : E → ℝ) (p u v : E) : ℝ :=
  ∑ i : ι, ∑ j : ι, coordinateMixedPartial b F i j (b.equivFun p) * b.repr u i * b.repr v j

theorem actual_printed_hessian_double_sum (b : Basis ι ℝ E) {F : E → ℝ}
    (hF : ContDiff ℝ 2 F) (p u v : E) :
    printedCoordinateHessian b F p u v = fderiv ℝ (fderiv ℝ F) p u v := by
  unfold printedCoordinateHessian
  simp_rw [actual_basis_mixed_partial_eq b hF,LinearEquiv.symm_apply_apply]
  exact (actual_basis_double_bilinear b (fderiv ℝ (fderiv ℝ F) p) u v).symm

private theorem actual_hessian_symmetric {F : E → ℝ}
    (hF : ContDiff ℝ 2 F) (p u v : E) :
    fderiv ℝ (fderiv ℝ F) p u v = fderiv ℝ (fderiv ℝ F) p v u := by
  have hr : minSmoothness ℝ 2 ≤ (2 : ℕ∞ω) := by
    simpa only [minSmoothness_of_isRCLikeNormedField] using (le_rfl : (2 : ℕ∞ω) ≤ 2)
  exact hF.contDiffAt.isSymmSndFDerivAt hr u v

theorem actual_basis_mixed_partial_symmetric (b : Basis ι ℝ E) {F : E → ℝ}
    (hF : ContDiff ℝ 2 F) (z : ι → ℝ) (i j : ι) :
    coordinateMixedPartial b F i j z = coordinateMixedPartial b F j i z := by
  rw [actual_basis_mixed_partial_eq b hF,actual_basis_mixed_partial_eq b hF]
  exact actual_hessian_symmetric hF (b.equivFun.symm z) (b i) (b j)

theorem actual_printed_hessian_basis_independent (b : Basis ι ℝ E) (c : Basis κ ℝ E)
    {F : E → ℝ} (hF : ContDiff ℝ 2 F) (p u v : E) :
    printedCoordinateHessian b F p u v = printedCoordinateHessian c F p u v :=
  (actual_printed_hessian_double_sum b hF p u v).trans
    (actual_printed_hessian_double_sum c hF p u v).symm

theorem actual_hessian_quadratic_laws {F : E → ℝ}
    (hF : ContDiff ℝ 2 F) (p u v : E) (t : ℝ) :
    let B := fderiv ℝ (fderiv ℝ F) p
    B (t • u) (t • u) = t ^ 2 * B u u ∧
    B (u + v) (u + v) = B u u + 2 * B u v + B v v := by
  let B := fderiv ℝ (fderiv ℝ F) p
  change B (t • u) (t • u) = t ^ 2 * B u u ∧
    B (u + v) (u + v) = B u u + 2 * B u v + B v v
  have hs : B v u = B u v := actual_hessian_symmetric hF p v u
  constructor
  · simp only [map_smul,_root_.smul_apply,smul_eq_mul]
    ring
  · simp only [map_add,_root_.add_apply]
    rw [hs]
    ring

#print axioms actual_basis_double_bilinear
#print axioms actual_printed_hessian_double_sum
#print axioms actual_basis_mixed_partial_symmetric
#print axioms actual_printed_hessian_basis_independent
#print axioms actual_hessian_quadratic_laws

end CannasHarness.Smooth.Ch20CoordinateHessian
