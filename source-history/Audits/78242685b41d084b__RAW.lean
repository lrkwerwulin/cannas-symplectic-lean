import CannasHarness.HW23ActualPolarAnnulusEndpointStokes

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualPolarAnnulusEndpointStokesRAW
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualPolarMomentPrimitive
open CannasHarness.Smooth.HW23ActualPolarAnnulusEndpointStokes

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ,P)

theorem raw_actualNativeAnnularOmegaPrimitiveEndpointIdentity
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hInv : ∀ (g : RadianCircle) (q : M) (u v : E),
      let D : E →L[ℝ] E := mfderiv IE IE (fun x : M => g +ᵥ x) q
      G (g +ᵥ q) (D u) (D v) = G q u v)
    (μ : M → ℝ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (a b : ℝ) (ha : 0 < a) (hab : a < b)
    (hData : ∀ s ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) (2*Real.pi),
      let y := ordinaryFixedPointChartCircle p e s t
      let c := extChartAt IE p
      y ∈ c.target ∧
      actualNativeRadianField (E := E) (c.symm y) ≠ 0 ∧
      (∀ v : E, v ≠ 0 → 0 < G (c.symm y) v v) ∧
      ContDiffAt ℝ 1 (ordinaryChartMetric p G) y ∧
      ContDiffAt ℝ 1 (fun z => μ (c.symm z)) y)
    (hHam : ∀ s ∈ Icc a b, ∀ t ∈ Icc (0:ℝ) (2*Real.pi), ∀ v : E,
      let y := ordinaryFixedPointChartCircle p e s t
      fderiv ℝ (fun z => μ ((extChartAt IE p).symm z)) y v =
        ordinaryChartMetric p Ω y (actualRadianChartField p y) v) :
    let J := fun q : P => (extChartAt IE p).symm (ordinaryFixedPointChartCircle p e q.1 q.2)
    let density := fun s t : ℝ =>
      let v := (show ℝ →L[ℝ] E from mfderiv IR IE (fun u : ℝ => J (u,t)) s) 1
      let w := (show ℝ →L[ℝ] E from mfderiv IR IE (fun u : ℝ => J (s,u)) t) 1
      Ω (J (s,t)) v w
    let A := fun q : P =>
      let x := J q
      let X := (show ℝ →L[ℝ] E from mfderiv IR IE (fun t : ℝ => (t : RadianCircle) +ᵥ x) 0) 1
      let D : P →L[ℝ] E := mfderiv IP IE J q
      Neg.neg (μ x) • (((G x X X)⁻¹ • G x X).comp D)
    markedEndpointIntegral (fun s => markedEndpointIntegral (density s) 0 (2*Real.pi)) a b =
      markedEndpointIntegral (fun t => A (b,t) ((0,1):P) - A (a,t) ((0,1):P)) 0 (2*Real.pi) :=
  actualPolarAnnulus_local_signedEndpointStokes p e hA G hInv μ Ω hSkew a b ha hab hData hHam

#print axioms raw_actualNativeAnnularOmegaPrimitiveEndpointIdentity
end CannasHarness.Smooth.HW23ActualPolarAnnulusEndpointStokesRAW
