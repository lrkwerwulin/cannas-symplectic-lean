import CannasHarness.HW23ActualChartMetricNorm

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ChartedSpace
open scoped Manifold ContDiff

namespace CannasHarness.Audit.HW23ActualChartMetricNorm
open CannasHarness.Smooth.HW23ActualChartMetricNorm
open CannasHarness.Smooth.HW23ActualChartMetricContraction

theorem actual_inverse_chart_four_metric_entries_RAW
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) :
    let c := extChartAt 𝓘(ℝ,E) p
    let z := c p
    let a := e.symm 1
    let b := e.symm Complex.I
    let D := fun y : E => (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm y)
    let F := fun (u v : E) (y : E) => G (c.symm y) (D y u) (D y v)
    ContinuousAt (F a a) z → ContinuousAt (F a b) z →
    ContinuousAt (F b a) z → ContinuousAt (F b b) z →
    ContinuousAt (fun y : E => ‖ordinaryChartMetric p G y - ordinaryChartMetric p G z‖) z := by
  dsimp only
  intro h₁₁ h₁₂ h₂₁ h₂₂
  exact actualChartMetric_operatorNorm_from_four e p G h₁₁ h₁₂ h₂₁ h₂₂

#print axioms actual_inverse_chart_four_metric_entries_RAW
end CannasHarness.Audit.HW23ActualChartMetricNorm
