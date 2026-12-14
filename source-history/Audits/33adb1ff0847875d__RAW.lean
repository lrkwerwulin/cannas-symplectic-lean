import CannasHarness.HW23ActualChartMetricContraction

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Audit.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local notation "C" => AddCircle (2 * Real.pi)
local instance : ChartedSpace ℝ C := actualAddCircleChartedSpace _ Real.two_pi_pos

theorem native_theta_in_ordinary_chart_RAW
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [AddAction C M]
    (p : M)
    (hA : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (fun gq : C × M => gq.1 +ᵥ gq.2))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (y : E) (hy : y ∈ (extChartAt 𝓘(ℝ,E) p).target) (v : E) :
    let c := extChartAt 𝓘(ℝ,E) p
    let q := c.symm y
    let X := (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun s : ℝ => (s : C) +ᵥ q) 0) 1
    let D := (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm y)
    let Y := deriv (fun s : ℝ => c ((s : C) +ᵥ q)) 0
    G q X (D v) / G q X X = G q (D Y) (D v) / G q (D Y) (D Y) :=
  by
    simpa only [actualNativeNormalizedCovector_apply,ordinaryChartMetric_apply,
      actualNativeRadianField,ordinaryChartInverseD,actualRadianChartField,actualRadianActionInChart] using
      actualNativeNormalizedCovector_pullback p hA G y hy v

#print axioms native_theta_in_ordinary_chart_RAW
end CannasHarness.Audit.HW23ActualChartMetricContraction
