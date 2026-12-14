import CannasHarness.HW23ActualSmallCircleMetricLimit

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Audit.HW23ActualSmallCircleMetricLimit
open CannasHarness.Smooth.HW23ActualSmallCircleMetricLimit
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local notation "C" => AddCircle (2 * Real.pi)
local instance : ChartedSpace ℝ C := actualAddCircleChartedSpace _ Real.two_pi_pos

theorem actual_radian_theta_small_circle_limit_RAW
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [AddAction C M]
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (hA : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞ (fun gq : C × M => gq.1 +ᵥ gq.2))
    (hP : ∀ g : C, g +ᵥ p = p)
    (hFinite : ({q : M | ∀ g : C, g +ᵥ q = q} : Set M).Finite)
    (hFree : ∀ q : M, (¬ ∀ g : C, g +ᵥ q = q) → ∀ g : C, g +ᵥ q = q → g = 0)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hDiag : ∀ v : E, G p v v = ‖v‖ ^ 2)
    (hInv : ∀ (g : C) (v : E),
      let P := (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : M => g +ᵥ q) p)
      G p (P v) (P v) = G p v v)
    (hG : ContinuousAt (fun y : E =>
      ‖ordinaryChartMetric p G y - ordinaryChartMetric p G (extChartAt 𝓘(ℝ,E) p p)‖)
      (extChartAt 𝓘(ℝ,E) p p)) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < δ → ∀ t : ℝ,
        let c := extChartAt 𝓘(ℝ,E) p
        let γ := fun s : ℝ => c p + r • e.symm (Complex.exp (Complex.I * (s : ℂ)))
        let y := γ t
        let q := c.symm y
        let X := (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun s : ℝ => (s : C) +ᵥ q) 0) 1
        let D := (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm y)
        let Y := deriv (fun s : ℝ => c ((s : C) +ᵥ q)) 0
        let V := r⁻¹ • Y
        let γdot := (show ℝ →L[ℝ] E from mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,E) (fun s : ℝ => c.symm (γ s)) t) 1
        y ∈ c.target ∧ X ≠ 0 ∧ 1/2 < G q (D V) (D V) ∧ r^2 / 2 < G q X X ∧
        |G q X γdot / G q X X - ((n : ℝ)⁻¹)| < ε := by
  simpa only [ordinaryFixedPointChartCircle,ordinaryUnitClock,actualNativeNormalizedCovector_apply,
    actualNativeRadianField,ordinaryChartInverseD,ordinaryChartMetric_apply,
    actualRadianChartField,actualRadianActionInChart] using
      actualSmallCircleNormalizedMetric_contraction_uniform p e hA hP hFinite hFree G hDiag hInv hG

#print axioms actual_radian_theta_small_circle_limit_RAW
end CannasHarness.Audit.HW23ActualSmallCircleMetricLimit
