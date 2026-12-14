import CannasHarness.HW23ActualMomentExcisionOverlap

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualMomentExcisionOverlapRAW
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualChartMetricMomentPrimitive
open CannasHarness.Smooth.HW23ActualMomentOrdinaryOverlap
open CannasHarness.Smooth.HW23ActualMomentExcisionOverlap

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ,P)

theorem raw_twoActualOrdinaryChartNegativeMomentCoefficients
    (p q : M) (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ)
    (y : E) (hy : y ∈ (extChartAt IE p).target)
    (hq : (extChartAt IE p).symm y ∈ (extChartAt IE q).source) :
    let β := fun (a : M) (z : E) =>
      let X := actualRadianChartField a z
      let B := ordinaryChartMetric a G z
      Neg.neg (μ ((extChartAt IE a).symm z)) • ((B X X)⁻¹ • B X)
    let T := fun z : E => extChartAt IE q ((extChartAt IE p).symm z)
    β p y = (β q (T y)).comp (fderiv ℝ T y) :=
  actualChartMinusMomentPrimitive_pullback_on_overlap p q hA G μ y hy hq

theorem raw_actualExcisionTrueHalfspaceOriginSignedDerivative
    [ProperSpace E] [T2Space M]
    (hF : (actualSurfaceFixedSet M).Finite)
    (e : E ≃ₗᵢ[ℝ] ℂ) (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hInv : ∀ (g : RadianCircle) (q : M) (u v : E),
      let D : E →L[ℝ] E := mfderiv IE IE (fun x : M => g +ᵥ x) q
      G (g +ᵥ q) (D u) (D v) = G q u v)
    (μ : M → ℝ) :
    ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R →
    ∀ p ∈ actualSurfaceFixedSet M, ∀ t : ℝ,
      let y := ordinaryFixedPointChartCircle p e r (-t)
      let x := (extChartAt IE p).symm y
      ∃ H : OpenPartialHomeomorph M P,
        x ∈ H.source ∧ H x = (0,0) ∧
        (∀ z ∈ H.source, z ∈ (actualFiniteFixedExcision (E := E) r : Set M) ↔ 0 ≤ (H z).1) ∧
        (∀ Ω : E →L[ℝ] E →L[ℝ] ℝ,
          actualNativeRadianField (E := E) x ≠ 0 →
          (∀ v : E, v ≠ 0 → 0 < G x v v) →
          DifferentiableAt ℝ (ordinaryChartMetric p G) y →
          DifferentiableAt ℝ (fun z => μ ((extChartAt IE p).symm z)) y →
          (∀ u v : E, Ω u v = -Ω v u) →
          (∀ v : E, fderiv ℝ (fun z => μ ((extChartAt IE p).symm z)) y v =
            Ω (actualRadianChartField p y) v) →
          ∀ u v : P,
            let A := fun w : P =>
              let z := H.symm w
              let X := (show ℝ →L[ℝ] E from mfderiv IR IE
                (fun t : ℝ => (t : RadianCircle) +ᵥ z) 0) 1
              let DZ : P →L[ℝ] E := mfderiv IP IE H.symm w
              Neg.neg (μ z) • (((G z X X)⁻¹ • G z X).comp DZ)
            let T := fun z : P => extChartAt IE p (H.symm z)
            fderiv ℝ A (0,0) u v - fderiv ℝ A (0,0) v u =
              Ω (fderiv ℝ T (0,0) u) (fderiv ℝ T (0,0) v)) :=
  actualExcision_boundaryOrigin_momentPrimitive hF e hA G hInv μ

#print axioms raw_twoActualOrdinaryChartNegativeMomentCoefficients
#print axioms raw_actualExcisionTrueHalfspaceOriginSignedDerivative
end CannasHarness.Smooth.HW23ActualMomentExcisionOverlapRAW
