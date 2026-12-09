import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Normed.Operator.Bilinear

noncomputable section
open Set Function
open scoped ContDiff

namespace CannasHarness.NativeDelzant

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In parameter coordinates, the derivative in the spatial variable is
the total derivative restricted to the second summand. -/
theorem chart_action_has_spatial_fderiv (f : F × E → E)
    (U : Set (F × E)) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (p : F × E) (hp : p ∈ U) :
    HasFDerivAt (fun y : E => f (p.1,y))
      ((fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ F E)) p.2 := by
  have h : ContDiffAt ℝ 1 f p := hf.contDiffAt (hU.mem_nhds hp)
  have h' := (h.differentiableAt one_ne_zero).hasFDerivAt
  let i : E →L[ℝ] F × E := ContinuousLinearMap.inr ℝ F E
  have hi : HasFDerivAt (fun y : E => (p.1,y)) i p.2 := by
    simpa only [i, ContinuousLinearMap.inr_apply, Prod.mk_add_mk, zero_add, add_zero] using
      i.hasFDerivAt.const_add (p.1, (0 : E))
  exact h'.comp p.2 hi

/-- The spatial derivatives are jointly continuous on the open coordinate domain. -/
theorem chart_action_continuousOn_spatial_fderiv (f : F × E → E)
    (U : Set (F × E)) (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U) :
    ContinuousOn (fun p : F × E => fderiv ℝ (fun y : E => f (p.1,y)) p.2) U := by
  have j := hf.continuousOn_fderiv_of_isOpen hU (by rfl)
  have k : ContinuousOn
      (fun p : F × E => (fderiv ℝ f p).comp (ContinuousLinearMap.inr ℝ F E)) U := by
    simpa only [Function.comp_def, ContinuousLinearMap.compL_apply] using
      (((ContinuousLinearMap.compL ℝ E (F × E) E).continuous.comp_continuousOn j).clm_apply
        (continuousOn_const (c := ContinuousLinearMap.inr ℝ F E)))
  refine k.congr ?_
  intro p hp
  exact (chart_action_has_spatial_fderiv f U hU hf p hp).fderiv

end CannasHarness.NativeDelzant
