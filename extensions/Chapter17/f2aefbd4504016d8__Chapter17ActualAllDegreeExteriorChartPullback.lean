import CannasHarness.Chapter17ActualFlatHodgeLaplacianStar
import CannasHarness.Chapter17ActualHodgeSmoothChartOverlap
import Mathlib.Analysis.Calculus.FDeriv.ContinuousAlternatingMap
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-! Literal chart-local naturality of the actual all-degree exterior
derivative in Cannas §17.1. There is no abstract stock form comparison. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

noncomputable section
open scoped ContDiff Topology BigOperators
open ContinuousAlternatingMap

namespace CannasHarness.Ch17HodgeStar

variable {d k : ℕ}

/-- Pulling the actual signed derivative slots by the same fixed
continuous linear map equals pulling the resulting alternating form. -/
theorem alternatize_actual_linear_pullback (L : CoordSpace d →L[ℝ] CoordSpace d)
    (T : CoordSpace d →L[ℝ] CoordAlt d k) :
    alternatizeUncurryFin ((compContinuousLinearMapCLM L).comp (T.comp L)) =
      (alternatizeUncurryFin T).compContinuousLinearMap L := by
  ext v
  simp +unfoldPartialApp [alternatizeUncurryFin_apply, Fin.removeNth, Function.comp_def]

/-- The second derivative of the actual coordinate map is the
symmetric Hessian, whose term disappears after signed alternation. -/
theorem actualChartExterior_hessian_term_zero (F : CoordSpace d → CoordSpace d)
    (α : CoordField d k) (x : CoordSpace d) (hF : ContDiffAt ℝ 2 F x) :
    alternatizeUncurryFin
      (((α (F x)).fderivCompContinuousLinearMap (fderiv ℝ F x)).comp
        (fderiv ℝ (fderiv ℝ F) x)) = 0 :=
  alternatizeUncurryFin_fderivCompContinuousLinearMap_eq_zero (α (F x)) (fderiv ℝ F x)
    (hF.isSymmSndFDerivAt (by simp))

/-- Actual pullback commutes with the native signed exterior at
an original coordinate point. The joint derivative really uses DF. -/
theorem frameExterior_actualChartPullForm_at (F : CoordSpace d → CoordSpace d)
    (α : CoordField d k) (x : CoordSpace d) (hF : ContDiffAt ℝ 2 F x)
    (hα : DifferentiableAt ℝ α (F x)) :
    frameExterior (actualChartPullForm F α) x =
      actualChartPullForm F (frameExterior α) x := by
  have hdf : DifferentiableAt ℝ F x := hF.differentiableAt (by simp)
  have hdfc : ContDiffAt ℝ 1 (fderiv ℝ F) x := hF.fderiv_right (by norm_num)
  have hd2f : DifferentiableAt ℝ (fderiv ℝ F) x := hdfc.differentiableAt (by simp)
  have hcomp : DifferentiableAt ℝ (fun y => α (F y)) x := hα.comp x hdf
  unfold frameExterior actualChartPullForm
  rw [fderiv_continuousAlternatingMapCompContinuousLinearMap hcomp hd2f,
    alternatizeUncurryFin_add,fderiv_fun_comp x hα hdf,
    actualChartExterior_hessian_term_zero F α x hF,add_zero]
  exact alternatize_actual_linear_pullback (fderiv ℝ F x) (fderiv ℝ α (F x))

/-- The pointwise identity restricts to the actual open source and
target domains; no extension is required to be smooth outside them. -/
theorem frameExterior_actualChartPullForm_on_open
    {U V : Set (CoordSpace d)} (hU : IsOpen U) (hV : IsOpen V)
    (F : CoordSpace d → CoordSpace d) (hF : ContDiffOn ℝ 2 F U) (hm : Set.MapsTo F U V)
    (α : CoordField d k) (hα : DifferentiableOn ℝ α V) :
    Set.EqOn (frameExterior (actualChartPullForm F α))
      (actualChartPullForm F (frameExterior α)) U := by
  intro x hx
  exact frameExterior_actualChartPullForm_at F α x
    (hF.contDiffAt (hU.mem_nhds hx)) ((hα (F x) (hm hx)).differentiableAt (hV.mem_nhds (hm hx)))

theorem frameExterior_actualChartPullForm_overlap
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (α : CoordField d k) (hα : DifferentiableOn ℝ α e.target) :
    Set.EqOn (frameExterior (actualChartPullForm e α))
      (actualChartPullForm e (frameExterior α)) e.source := by
  have hOrder : (2 : ℕ∞ω) ≤ ∞ := WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  exact frameExterior_actualChartPullForm_on_open e.open_source e.open_target e
    (he.1.of_le hOrder) (fun _ hx => e.map_source hx) α hα

#print axioms alternatize_actual_linear_pullback
#print axioms actualChartExterior_hessian_term_zero
#print axioms frameExterior_actualChartPullForm_at
#print axioms frameExterior_actualChartPullForm_on_open
#print axioms frameExterior_actualChartPullForm_overlap
end CannasHarness.Ch17HodgeStar
