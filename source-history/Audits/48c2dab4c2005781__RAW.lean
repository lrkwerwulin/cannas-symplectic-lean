import CannasHarness.HW23ActualPolarMomentPrimitive

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualPolarMomentPrimitiveRAW
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualPolarMomentPrimitive

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "P" => (ℝ × ℝ)
local notation "IP" => 𝓘(ℝ,P)

theorem raw_actualPolarNativeMomentPrimitiveRadianSeam
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ) (μ : M → ℝ) (r : ℝ)
    (h0 : ordinaryFixedPointChartCircle p e r 0 ∈ (extChartAt IE p).target)
    (h1 : ordinaryFixedPointChartCircle p e r (2*Real.pi) ∈ (extChartAt IE p).target) :
    let J := fun q : P => (extChartAt IE p).symm (ordinaryFixedPointChartCircle p e q.1 q.2)
    let F := fun q : P =>
      let x := J q
      let X := (show ℝ →L[ℝ] E from mfderiv IR IE (fun t : ℝ => (t : RadianCircle) +ᵥ x) 0) 1
      let L : P →L[ℝ] E := mfderiv IP IE J q
      Neg.neg (μ x) • (((G x X X)⁻¹ • G x X).comp L)
    F (r,2*Real.pi) ((1,0):P) = F (r,0) ((1,0):P) :=
  actualExcisionPolarMomentPrimitive_radial_seam p e G μ r h0 h1

theorem raw_actualNativePolarMomentExterior
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hInv : ∀ (g : RadianCircle) (q : M) (u v : E),
      let D : E →L[ℝ] E := mfderiv IE IE (fun x : M => g +ᵥ x) q
      G (g +ᵥ q) (D u) (D v) = G q u v)
    (μ : M → ℝ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (r t : ℝ)
    (hq : ordinaryFixedPointChartCircle p e r t ∈ (extChartAt IE p).target)
    (hMove : actualNativeRadianField (E := E)
      ((extChartAt IE p).symm (ordinaryFixedPointChartCircle p e r t)) ≠ 0)
    (hPos : ∀ v : E, v ≠ 0 →
      0 < G ((extChartAt IE p).symm (ordinaryFixedPointChartCircle p e r t)) v v)
    (hMetric : DifferentiableAt ℝ (ordinaryChartMetric p G) (ordinaryFixedPointChartCircle p e r t))
    (hMu : DifferentiableAt ℝ (fun z => μ ((extChartAt IE p).symm z))
      (ordinaryFixedPointChartCircle p e r t))
    (hHam : let y := ordinaryFixedPointChartCircle p e r t
      ∀ v : E, fderiv ℝ (fun z => μ ((extChartAt IE p).symm z)) y v =
        ordinaryChartMetric p Ω y (actualRadianChartField p y) v) :
    let J := fun q : P => (extChartAt IE p).symm (ordinaryFixedPointChartCircle p e q.1 q.2)
    let A := actualExcisionPolarMomentPrimitive p e G μ
    let v := (show ℝ →L[ℝ] E from mfderiv IR IE (fun s : ℝ => J (s,t)) r) 1
    let w := (show ℝ →L[ℝ] E from mfderiv IR IE (fun s : ℝ => J (r,s)) t) 1
    fderiv ℝ A (r,t) ((1,0):P) ((0,1):P) - fderiv ℝ A (r,t) ((0,1):P) ((1,0):P) =
      Ω (J (r,t)) v w :=
  actualExcisionPolarMomentPrimitive_signedDerivative p e hA G hInv μ Ω hSkew r t hq hMove hPos hMetric hMu hHam

#print axioms raw_actualPolarNativeMomentPrimitiveRadianSeam
#print axioms raw_actualNativePolarMomentExterior
end CannasHarness.Smooth.HW23ActualPolarMomentPrimitiveRAW
