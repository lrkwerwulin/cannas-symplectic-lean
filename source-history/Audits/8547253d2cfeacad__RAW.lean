import CannasHarness.HW23ActualPolarClockReversal

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualClockReversalRAW
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualInnerBoundaryFiniteMeshIntegral
open CannasHarness.Smooth.HW23ActualPolarMomentPrimitive
open CannasHarness.Smooth.HW23ActualPolarClockReversal

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => (ℝ × ℝ)
local notation "T" => (2 * Real.pi)

theorem raw_measuredForwardPrimitiveOppositeNativeClockwiseEndpoint
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (r : ℝ)
    (hy : ∀ t ∈ Icc (0:ℝ) T,
      ordinaryFixedPointChartCircle p e r t ∈ (extChartAt IE p).target)
    (hf : ContinuousOn (fun t : ℝ => actualExcisionPolarMomentPrimitive p e G μ (r,t) ((0,1):P))
      (Icc 0 T)) :
    markedEndpointIntegral
      (fun t : ℝ => actualExcisionPolarMomentPrimitive p e G μ (r,t) ((0,1):P)) 0 T =
      -markedEndpointIntegral (actualClockwisePrimitiveCoeff p e μ G r) 0 T :=
  actualForwardPolarMomentEndpoint_eq_neg_clockwise p e G μ r hy hf

#print axioms raw_measuredForwardPrimitiveOppositeNativeClockwiseEndpoint
end CannasHarness.Smooth.HW23ActualClockReversalRAW
