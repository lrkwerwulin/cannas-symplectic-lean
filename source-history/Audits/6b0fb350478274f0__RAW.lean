import CannasHarness.Chapter17ActualAllDegreeExteriorChartPullback

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped BigOperators
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_native_signed_chart_omitted_slots {d k : ℕ}
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (α : CoordField d k) (hα : DifferentiableOn ℝ α e.target)
    (x : CoordSpace d) (hx : x ∈ e.source) (v : Fin (k+1) → CoordSpace d) :
    (∑ i : Fin (k+1), (-1 : ℤ)^i.val •
      fderiv ℝ (fun y => (α (e y)).compContinuousLinearMap (fderiv ℝ e y)) x (v i) (i.removeNth v)) =
    ∑ i : Fin (k+1), (-1 : ℤ)^i.val •
      fderiv ℝ α (e x) (fderiv ℝ e x (v i)) ((fderiv ℝ e x) ∘ i.removeNth v) := by
  have eq := congrArg (fun β : CoordAlt d (k+1) => β v)
    ((frameExterior_actualChartPullForm_overlap e he α hα) hx)
  change frameExterior (actualChartPullForm e α) x v =
    frameExterior α (e x) (fderiv ℝ e x ∘ v) at eq
  rw [frameExterior_eval,frameExterior_eval] at eq
  exact eq

theorem raw_Ch17_1_native_three_form_exterior_in_actual_chart {d : ℕ}
    (e : OpenPartialHomeomorph (CoordSpace d) (CoordSpace d)) (he : PositiveSmoothOverlap e)
    (α : CoordSpace d → CoordAlt d 3) (hα : DifferentiableOn ℝ α e.target)
    (x : CoordSpace d) (hx : x ∈ e.source) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (fun y => (α (e y)).compContinuousLinearMap (fderiv ℝ e y)) x) =
    (ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ α (e x))).compContinuousLinearMap
      (fderiv ℝ e x) :=
  (frameExterior_actualChartPullForm_overlap e he α hα) hx

theorem raw_Ch17_1_native_arbitrary_degree_chart_Hessian_vanishes {d k : ℕ}
    (F : CoordSpace d → CoordSpace d) (α : CoordSpace d → CoordAlt d k)
    (x : CoordSpace d) (hF : ContDiffAt ℝ 2 F x) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (((α (F x)).fderivCompContinuousLinearMap (fderiv ℝ F x)).comp
        (fderiv ℝ (fderiv ℝ F) x)) = 0 :=
  actualChartExterior_hessian_term_zero F α x hF

#print axioms raw_Ch17_1_native_signed_chart_omitted_slots
#print axioms raw_Ch17_1_native_three_form_exterior_in_actual_chart
#print axioms raw_Ch17_1_native_arbitrary_degree_chart_Hessian_vanishes
