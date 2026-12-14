import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Normed.Module.Alternating.Uncurry.Fin

/-! The literal moving pullback derivative and its alternation for two
possibly different real model spaces. No chart, orientation or rank
assumption is made about the coefficient map. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open ContinuousAlternatingMap
open scoped ContDiff
namespace CannasHarness.Chapter14ActualComplexification

section
variable {E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
variable {k : ℕ}

theorem cx_alternatize_cross_model_linear_pullback (L : E →L[ℝ] F)
    (T : F →L[ℝ] F [⋀^Fin k]→L[ℝ] V) :
    alternatizeUncurryFin ((compContinuousLinearMapCLM L).comp (T.comp L)) =
      (alternatizeUncurryFin T).compContinuousLinearMap L := by
  ext v
  simp +unfoldPartialApp [alternatizeUncurryFin_apply, Fin.removeNth, Function.comp_def]

theorem cx_alternatize_cross_model_hessian_zero (G : E → F)
    (A : F → F [⋀^Fin k]→L[ℝ] V) (z : E) (hG : ContDiffAt ℝ 2 G z) :
    alternatizeUncurryFin (((A (G z)).fderivCompContinuousLinearMap (fderiv ℝ G z)).comp
      (fderiv ℝ (fderiv ℝ G) z)) = 0 :=
  alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero (A (G z)) (fderiv ℝ G z)
    (hG.isSymmSndFDerivAt (by simp))

theorem cx_alternatize_cross_model_fderiv_pullback (G : E → F)
    (A : F → F [⋀^Fin k]→L[ℝ] V) (z : E) (hG : ContDiffAt ℝ 2 G z)
    (hA : DifferentiableAt ℝ A (G z)) :
    alternatizeUncurryFin
      (fderiv ℝ (fun y => (A (G y)).compContinuousLinearMap (fderiv ℝ G y)) z) =
      (alternatizeUncurryFin (fderiv ℝ A (G z))).compContinuousLinearMap (fderiv ℝ G z) := by
  have hg₁ : DifferentiableAt ℝ G z := hG.differentiableAt (by simp)
  have hg₂ : ContDiffAt ℝ 1 (fderiv ℝ G) z := hG.fderiv_right (by norm_num)
  have hg₃ : DifferentiableAt ℝ (fderiv ℝ G) z := hg₂.differentiableAt (by simp)
  have hcomp : DifferentiableAt ℝ (fun y => A (G y)) z := hA.comp z hg₁
  rw [fderiv_continuousAlternatingMapCompContinuousLinearMap hcomp hg₃,
    alternatizeUncurryFin_add, fderiv_fun_comp z hA hg₁,
    cx_alternatize_cross_model_hessian_zero G A z hG, add_zero]
  exact cx_alternatize_cross_model_linear_pullback (fderiv ℝ G z) (fderiv ℝ A (G z))

end

#print axioms cx_alternatize_cross_model_linear_pullback
#print axioms cx_alternatize_cross_model_hessian_zero
#print axioms cx_alternatize_cross_model_fderiv_pullback

end CannasHarness.Chapter14ActualComplexification
