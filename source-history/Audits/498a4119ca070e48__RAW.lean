import CannasHarness.Chapter20ActualCoordinateHessianQuadratic

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Module
open scoped ContDiff BigOperators
open CannasHarness.Smooth.Ch20CoordinateHessian

namespace CannasRawCh20CoordinateHessian

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

private def literalMixed (b : Basis ι ℝ E) (F : E → ℝ) (p : E) (i j : ι) : ℝ :=
  let z := b.equivFun p
  deriv (fun t : ℝ =>
    deriv (fun s : ℝ => F (b.equivFun.symm (Function.update (Function.update z i t) j s)))
      (Function.update z i t j)) (z i)

theorem literal_mixed_coordinate_entry (b : Basis ι ℝ E) (F : E → ℝ) (hF : ContDiff ℝ ∞ F)
    (p : E) (i j : ι) :
    literalMixed b F p i j = fderiv ℝ (fderiv ℝ F) p (b i) (b j) := by
  change coordinateMixedPartial b F i j (b.equivFun p) = _
  rw [actual_basis_mixed_partial_eq b (contDiff_infty.mp hF 2),LinearEquiv.symm_apply_apply]

theorem literal_printed_hessian_in_basis (b : Basis ι ℝ E) (F : E → ℝ) (hF : ContDiff ℝ ∞ F)
    (p u : E) :
    (∑ i : ι, ∑ j : ι, literalMixed b F p i j * b.repr u i * b.repr u j) =
      fderiv ℝ (fderiv ℝ F) p u u :=
  actual_printed_hessian_double_sum b (contDiff_infty.mp hF 2) p u u

theorem literal_independent_of_basis (b : Basis ι ℝ E) (c : Basis κ ℝ E)
    (F : E → ℝ) (hF : ContDiff ℝ ∞ F) (p u : E) :
    (∑ i : ι, ∑ j : ι, literalMixed b F p i j * b.repr u i * b.repr u j) =
    (∑ i : κ, ∑ j : κ, literalMixed c F p i j * c.repr u i * c.repr u j) :=
  actual_printed_hessian_basis_independent b c (contDiff_infty.mp hF 2) p u u

#print axioms literal_mixed_coordinate_entry
#print axioms literal_printed_hessian_in_basis
#print axioms literal_independent_of_basis

end CannasRawCh20CoordinateHessian
