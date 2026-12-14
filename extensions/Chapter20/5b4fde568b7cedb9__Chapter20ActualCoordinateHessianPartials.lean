import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Tactic.Ring

/-! The actual coordinate partials used in Cannas §20.1. The i-th
coordinate varies as an actual scalar variable, with all others fixed
in the original basis; the chart is not a supplied Hessian matrix. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Module Function
open scoped ContDiff
namespace CannasHarness.Smooth.Ch20CoordinateHessian

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [Fintype ι] [DecidableEq ι]

def coordinateLine (b : Basis ι ℝ E) (z : ι → ℝ) (i : ι) (t : ℝ) : E :=
  b.equivFun.symm (Function.update z i t)

def coordinatePartial (b : Basis ι ℝ E) (F : E → ℝ) (i : ι) (z : ι → ℝ) : ℝ :=
  deriv (fun t : ℝ => F (coordinateLine b z i t)) (z i)

/-- First differentiate in the j coordinate, then in the i
coordinate, in the same original chart. -/
def coordinateMixedPartial (b : Basis ι ℝ E) (F : E → ℝ) (i j : ι) (z : ι → ℝ) : ℝ :=
  deriv (fun t : ℝ => coordinatePartial b F j (Function.update z i t)) (z i)

theorem actual_basis_update_real_affine (b : Basis ι ℝ E) (z : ι → ℝ)
    (i : ι) (t : ℝ) : coordinateLine b z i t = b.equivFun.symm z + (t - z i) • b i := by
  apply b.equivFun.injective
  unfold coordinateLine
  rw [LinearEquiv.apply_symm_apply,map_add,map_smul,LinearEquiv.apply_symm_apply]
  funext j
  by_cases h : j = i
  · subst j
    simp only [Function.update_self,Pi.add_apply,Pi.smul_apply,Basis.equivFun_self,if_pos,
      smul_eq_mul,mul_one]
    ring
  · have hf : i ≠ j := fun he => h he.symm
    simp only [Function.update_of_ne h,Pi.add_apply,Pi.smul_apply,
      Basis.equivFun_self,if_neg hf,smul_eq_mul,mul_zero,add_zero]

theorem actual_basis_coordinate_line_derivative (b : Basis ι ℝ E) (z : ι → ℝ)
    (i : ι) (t : ℝ) : HasDerivAt (coordinateLine b z i) (b i) t := by
  have he : coordinateLine b z i = fun s : ℝ => b.equivFun.symm z + (s - z i) • b i :=
    funext (actual_basis_update_real_affine b z i)
  rw [he]
  simpa only [one_smul] using (((hasDerivAt_id' t).sub_const (z i)).smul_const (b i)).const_add
    (b.equivFun.symm z)

theorem actual_basis_partial_eq (b : Basis ι ℝ E) {F : E → ℝ}
    (hF : Differentiable ℝ F) (i : ι) (z : ι → ℝ) :
    coordinatePartial b F i z = fderiv ℝ F (b.equivFun.symm z) (b i) := by
  have he : coordinateLine b z i (z i) = b.equivFun.symm z := by
    simp only [coordinateLine,Function.update_eq_self]
  have hf := (hF (coordinateLine b z i (z i))).hasFDerivAt
  rw [← he]
  exact (hf.comp_hasDerivAt (z i) (actual_basis_coordinate_line_derivative b z i (z i))).deriv

theorem actual_basis_mixed_partial_eq (b : Basis ι ℝ E) {F : E → ℝ}
    (hF : ContDiff ℝ 2 F) (i j : ι) (z : ι → ℝ) :
    coordinateMixedPartial b F i j z = fderiv ℝ (fderiv ℝ F) (b.equivFun.symm z) (b i) (b j) := by
  have hf := hF.differentiable (by decide)
  have hD : Differentiable ℝ (fderiv ℝ F) :=
    (hF.fderiv_right (m := 1) (by decide)).differentiable_one
  have he : coordinateLine b z i (z i) = b.equivFun.symm z := by
    simp only [coordinateLine,Function.update_eq_self]
  have hg : (fun t : ℝ => coordinatePartial b F j (Function.update z i t)) =
      (fun t : ℝ => fderiv ℝ F (coordinateLine b z i t) (b j)) :=
    funext fun t => actual_basis_partial_eq b hf j (Function.update z i t)
  unfold coordinateMixedPartial
  rw [hg,← he]
  have hd := (hD (coordinateLine b z i (z i))).hasFDerivAt.comp_hasDerivAt
    (z i) (actual_basis_coordinate_line_derivative b z i (z i))
  simpa only [Function.comp_apply,map_zero,add_zero] using
    (hd.clm_apply (hasDerivAt_const (z i) (b j))).deriv

#print axioms actual_basis_update_real_affine
#print axioms actual_basis_coordinate_line_derivative
#print axioms actual_basis_partial_eq
#print axioms actual_basis_mixed_partial_eq

end CannasHarness.Smooth.Ch20CoordinateHessian
