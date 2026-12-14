import CannasHarness.HW23ActualMeasuredAnnulusFlux

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualMeasuredAnnulusFluxRAW
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualInnerBoundaryFiniteMeshIntegral
open CannasHarness.Smooth.HW23ActualPolarMomentPrimitive
open CannasHarness.Smooth.HW23ActualPolarClockReversal
open CannasHarness.Smooth.HW23ActualMeasuredAnnulusFlux

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => (ℝ × ℝ)
local notation "T" => (2 * Real.pi)

theorem raw_measuredNativeAnnulusOmegaHasClockwiseInnerMinusOuter
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hInv : ∀ (g : RadianCircle) (q : M) (u v : E),
      let D : E →L[ℝ] E := mfderiv IE IE (fun x : M => g +ᵥ x) q
      G (g +ᵥ q) (D u) (D v) = G q u v)
    (μ : M → ℝ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hData : ∀ s ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) T,
      ActualAnnularPolarMomentData p e G μ (s,t))
    (hHam : ∀ s ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) T,
      ActualAnnularPolarHamiltonEquation p e μ Ω (s,t)) :
    let J := fun q : P => (extChartAt IE p).symm (ordinaryFixedPointChartCircle p e q.1 q.2)
    let density := fun s t : ℝ =>
      let v := (show ℝ →L[ℝ] E from mfderiv IR IE (fun u : ℝ => J (u,t)) s) 1
      let w := (show ℝ →L[ℝ] E from mfderiv IR IE (fun u : ℝ => J (s,u)) t) 1
      Ω (J (s,t)) v w
    markedEndpointIntegral (fun s => markedEndpointIntegral (density s) 0 T) a b =
      markedEndpointIntegral (actualClockwisePrimitiveCoeff p e μ G a) 0 T -
        markedEndpointIntegral (actualClockwisePrimitiveCoeff p e μ G b) 0 T :=
  actualMeasuredAnnularOmegaEndpoint_eq_clockwise p e hA G hInv μ Ω hSkew a b ha hab hData hHam

#print axioms raw_measuredNativeAnnulusOmegaHasClockwiseInnerMinusOuter
end CannasHarness.Smooth.HW23ActualMeasuredAnnulusFluxRAW
