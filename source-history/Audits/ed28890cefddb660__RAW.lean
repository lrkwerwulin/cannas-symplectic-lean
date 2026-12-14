import CannasHarness.HW23ActualChartMetricMomentPrimitive

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualMetricMomentPrimitiveRAW
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualRadianMovingChartJet
open CannasHarness.Smooth.HW23ActualChartMetricMomentPrimitive

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)

theorem raw_actualRadianMovingMixedJet
    (p : M) (hA : ActualRadianActionSmooth (E := E) (M := M))
    (y : E) (hy : y ∈ (extChartAt IE p).target) (v : E) :
    let c := extChartAt IE p
    let A := fun (t : ℝ) (z : E) => c ((t : RadianCircle) +ᵥ c.symm z)
    let X := fun z : E => deriv (fun t : ℝ => A t z) 0
    HasDerivAt (fun t : ℝ => fderiv ℝ (A t) y v) (fderiv ℝ X y v) 0 :=
  actualRadianActionInChart_spaceJet_timeDerivative p hA y hy v

theorem raw_actualNegativeMomentMetricConnectionSignedDerivative
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (y : E)
    (hy : y ∈ (extChartAt IE p).target)
    (hMove : actualNativeRadianField (E := E) ((extChartAt IE p).symm y) ≠ 0)
    (hPos : ∀ v : E, v ≠ 0 → 0 < G ((extChartAt IE p).symm y) v v)
    (hMetric : DifferentiableAt ℝ (ordinaryChartMetric p G) y)
    (hMu : DifferentiableAt ℝ (fun z => μ ((extChartAt IE p).symm z)) y)
    (Ω : E →L[ℝ] E →L[ℝ] ℝ) (hSkew : ∀ u v : E, Ω u v = -Ω v u)
    (hHam : ∀ v : E, fderiv ℝ (fun z => μ ((extChartAt IE p).symm z)) y v =
      Ω (actualRadianChartField p y) v)
    (hInv : ∀ᶠ t in 𝓝 (0:ℝ), ∀ v : E,
      actualRadianChartNormalizedCovector p G (actualRadianActionInChart p (t,y))
          (fderiv ℝ (fun z => actualRadianActionInChart p (t,z)) y v) =
        actualRadianChartNormalizedCovector p G y v) :
    let β := fun z : E =>
      let X := actualRadianChartField p z
      let B := ordinaryChartMetric p G z
      Neg.neg (μ ((extChartAt IE p).symm z)) • ((B X X)⁻¹ • B X)
    ∀ u v : E, fderiv ℝ β y u v - fderiv ℝ β y v u = Ω u v :=
  actualChartMinusMomentPrimitive_signedDerivative p e hA G μ y hy hMove hPos hMetric hMu Ω hSkew hHam hInv

#print axioms raw_actualRadianMovingMixedJet
#print axioms raw_actualNegativeMomentMetricConnectionSignedDerivative
end CannasHarness.Smooth.HW23ActualMetricMomentPrimitiveRAW
