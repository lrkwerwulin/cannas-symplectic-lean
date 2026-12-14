import CannasHarness.HW23ActualPolarDiskEndpointIdentity

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualPolarDiskEndpointIdentityRAW
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualMeasuredAnnulusFlux
open CannasHarness.Smooth.HW23ActualPolarDiskEndpointIdentity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => (ℝ × ℝ)
local notation "T" => (2 * Real.pi)

theorem raw_fullLocalPolarDiskFixWeightMinusClockwiseEndpoint
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (hFix : ∀ g : RadianCircle, g +ᵥ p = p)
    (hFinite : (actualSurfaceFixedSet M).Finite)
    (hFree : ∀ q ∉ actualSurfaceFixedSet M, ∀ g : RadianCircle, g +ᵥ q = q → g = 0)
    (μ : M → ℝ) (hμ : Continuous μ)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContinuousOn (ordinaryChartMetric p G) (extChartAt IE p).target)
    (hPos : ∀ q : M, ∀ v : E, v ≠ 0 → 0 < G q v v)
    (diag : ∀ v : E, G p v v = ‖v‖^2)
    (invAt : ∀ (g : RadianCircle) (v : E),
      G p (actualFixedTangent IE p g v) (actualFixedTangent IE p g v) = G p v v)
    (hInv : ∀ (g : RadianCircle) (q : M) (u v : E),
      let D : E →L[ℝ] E := mfderiv IE IE (fun x : M => g +ᵥ x) q
      G (g +ᵥ q) (D u) (D v) = G q u v)
    (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (hΩ : ContinuousOn (fun y : E =>
      let c := extChartAt IE p
      let D : E →L[ℝ] E := mfderiv IE IE c.symm y
      Ω (c.symm y) (D (e.symm 1)) (D (e.symm Complex.I))) (extChartAt IE p).target)
    (b : ℝ) (hb : 0 < b)
    (hData : ∀ s ∈ Ioc (0:ℝ) b, ∀ t ∈ Icc (0:ℝ) T,
      ActualAnnularPolarMomentData p e G μ (s,t))
    (hHam : ∀ s ∈ Ioc (0:ℝ) b, ∀ t ∈ Icc (0:ℝ) T,
      ActualAnnularPolarHamiltonEquation p e μ Ω (s,t)) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      let J := fun q : P => (extChartAt IE p).symm (ordinaryFixedPointChartCircle p e q.1 q.2)
      let density := fun s t : ℝ =>
        let v := (show ℝ →L[ℝ] E from mfderiv IR IE (fun u : ℝ => J (u,t)) s) 1
        let w := (show ℝ →L[ℝ] E from mfderiv IR IE (fun u : ℝ => J (s,u)) t) 1
        Ω (J (s,t)) v w
      markedEndpointIntegral (fun s => markedEndpointIntegral (density s) 0 T) 0 b =
        T*(μ p/(n:ℝ)) - markedEndpointIntegral (actualClockwisePrimitiveCoeff p e μ G b) 0 T :=
  actualPolarDiskEndpoint_eq_fixedPoint_minus_clockwise p e hA hFix hFinite hFree μ hμ G hG
    hPos diag invAt hInv Ω hSkew hΩ b hb hData hHam

#print axioms raw_fullLocalPolarDiskFixWeightMinusClockwiseEndpoint
end CannasHarness.Smooth.HW23ActualPolarDiskEndpointIdentityRAW
