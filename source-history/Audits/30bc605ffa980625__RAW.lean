import CannasHarness.HW23ActualInvariantMetricMomentPrimitive

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualInvariantMetricMomentPrimitiveRAW
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualRadianInvariantMetricTransport
open CannasHarness.Smooth.HW23ActualChartMetricMomentPrimitive
open CannasHarness.Smooth.HW23ActualInvariantMetricMomentPrimitive

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem raw_nativeTrueRadianGeneratorEquivariance
    (hA : ActualRadianActionSmooth (E := E) (M := M)) (g : RadianCircle) (q : M) :
    (show ℝ →L[ℝ] E from mfderiv IR IE (fun t : ℝ => (t : RadianCircle) +ᵥ (g +ᵥ q)) 0) 1 =
      (show E →L[ℝ] E from mfderiv IE IE (fun w : M => g +ᵥ w) q)
        ((show ℝ →L[ℝ] E from mfderiv IR IE (fun t : ℝ => (t : RadianCircle) +ᵥ q) 0) 1) :=
  actualNativeRadianField_equivariant hA g q

theorem raw_negativeMomentPrimitive_of_actualAmbientMetricInvariant
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hInv : ∀ (g : RadianCircle) (q : M) (u v : E),
      let D : E →L[ℝ] E := mfderiv IE IE (fun x : M => g +ᵥ x) q
      G (g +ᵥ q) (D u) (D v) = G q u v)
    (μ : M → ℝ) (y : E) (hy : y ∈ (extChartAt IE p).target)
    (hMove : actualNativeRadianField (E := E) ((extChartAt IE p).symm y) ≠ 0)
    (hPos : ∀ v : E, v ≠ 0 → 0 < G ((extChartAt IE p).symm y) v v)
    (hMetric : DifferentiableAt ℝ (ordinaryChartMetric p G) y)
    (hMu : DifferentiableAt ℝ (fun z => μ ((extChartAt IE p).symm z)) y)
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) (hSkew : ∀ u v : E, Ω u v = -Ω v u)
    (hHam : ∀ v : E, fderiv ℝ (fun z => μ ((extChartAt IE p).symm z)) y v =
      Ω (actualRadianChartField p y) v) :
    let β := fun z : E =>
      let X := actualRadianChartField p z
      let B := ordinaryChartMetric p G z
      Neg.neg (μ ((extChartAt IE p).symm z)) • ((B X X)⁻¹ • B X)
    ∀ u v : E, fderiv ℝ β y u v - fderiv ℝ β y v u = Ω u v :=
  actualChartMinusMomentPrimitive_signedDerivative_of_invariant_metric
    p e hA G hInv μ y hy hMove hPos hMetric hMu Ω hSkew hHam

#print axioms raw_nativeTrueRadianGeneratorEquivariance
#print axioms raw_negativeMomentPrimitive_of_actualAmbientMetricInvariant
end CannasHarness.Smooth.HW23ActualInvariantMetricMomentPrimitiveRAW
