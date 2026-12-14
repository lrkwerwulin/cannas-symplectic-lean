import CannasHarness.HW23ActualFixedPointMixedJet

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Audit.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local instance : ChartedSpace ℝ (AddCircle (2 * Real.pi)) :=
  actualAddCircleChartedSpace _ Real.two_pi_pos

/-- Read against the literal ordinary coordinate function and actual
manifold derivative. There is no chosen equivariant chart, no
hypothesis equating two derivatives, and no assumed tangent weight. -/
theorem actual_fixed_point_mixed_derivative_RAW
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] (p : M)
    (hA : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun gq : AddCircle (2 * Real.pi) × M => gq.1 +ᵥ gq.2))
    (hP : ∀ g : AddCircle (2 * Real.pi), g +ᵥ p = p) (v : E) :
    HasDerivAt
      (fun t : ℝ => (show E →L[ℝ] E from
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : M => (t : AddCircle (2 * Real.pi)) +ᵥ q) p) v)
      (fderiv ℝ (fun y : E => deriv (fun t : ℝ =>
        extChartAt 𝓘(ℝ,E) p
          ((t : AddCircle (2 * Real.pi)) +ᵥ (extChartAt 𝓘(ℝ,E) p).symm y)) 0)
        (extChartAt 𝓘(ℝ,E) p p) v) 0 :=
  actualRadianChartField_mixedJet p hA hP v

#print axioms actual_fixed_point_mixed_derivative_RAW
end CannasHarness.Audit.HW23ActualFixedPointMixedJet
