import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

set_option autoImplicit false
open Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch27ChartDerivative

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- The derivatives of a differentiable chart and its differentiable inverse
are inverse maps, using only the chart's true source and target germs. -/
theorem fderiv_chart_left_right (e : OpenPartialHomeomorph X Y) {x : X}
    (hx : x ∈ e.source) (he : DifferentiableAt ℝ e x)
    (hi : DifferentiableAt ℝ e.symm (e x)) :
    (fderiv ℝ e.symm (e x)).comp (fderiv ℝ e x) = ContinuousLinearMap.id ℝ X ∧
    (fderiv ℝ e x).comp (fderiv ℝ e.symm (e x)) = ContinuousLinearMap.id ℝ Y := by
  have hleft := hi.hasFDerivAt.comp x he.hasFDerivAt
  have hh : e.symm (e x) = x := e.left_inv hx
  constructor
  · exact (hleft.congr_of_eventuallyEq ((e.eventually_left_inverse hx).mono fun _ h ↦ h.symm)).unique
      (hasFDerivAt_id x)
  · have he' : HasFDerivAt e (fderiv ℝ e x) (e.symm (e x)) := by rw [hh]; exact he.hasFDerivAt
    have hr := he'.comp (e x) hi.hasFDerivAt
    exact (hr.congr_of_eventuallyEq ((e.eventually_right_inverse' hx).mono fun _ h ↦ h.symm)).unique
      (hasFDerivAt_id (e x))

end CannasHarness.Smooth.Ch27ChartDerivative
