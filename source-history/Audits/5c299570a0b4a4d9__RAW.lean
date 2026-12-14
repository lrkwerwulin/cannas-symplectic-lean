import CannasHarness.HW23ActualExcisionOmegaPolar

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology Metric
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualExcisionOmegaPolarRAW
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualFixedPointExcision
open CannasHarness.Smooth.HW23ActualExcisionOmegaPolar

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem raw_nativeRadianPolarSignedCoefficient
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (r t : ℝ) (hy : ordinaryFixedPointChartCircle p e r t ∈ (extChartAt IE p).target) :
    let c := extChartAt IE p
    let Y := fun (s a : ℝ) => c.symm (c p + s • e.symm (Complex.exp (Complex.I * (a : ℂ))))
    let y := ordinaryFixedPointChartCircle p e r t
    let v := (show ℝ →L[ℝ] E from mfderiv IR IE (fun s : ℝ => Y s t) r) 1
    let w := (show ℝ →L[ℝ] E from mfderiv IR IE (fun a : ℝ => Y r a) t) 1
    let L : E →L[ℝ] E := mfderiv IE IE c.symm y
    Ω (Y r t) v w = r * Ω (Y r t) (L (e.symm 1)) (L (e.symm Complex.I)) :=
  actualExcisionNativePolarCoefficient_eq p e Ω hSkew r t hy

theorem raw_signedDensityOnSimultaneousNativeClosedDisks
    [ProperSpace E] [T2Space M] [AddAction RadianCircle M]
    (hF : (actualSurfaceFixedSet M).Finite)
    (e : E ≃ₗᵢ[ℝ] ℂ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (hCont : ∀ p ∈ actualSurfaceFixedSet M,
      ContinuousAt (fun y : E =>
        let c := extChartAt IE p
        let L : E →L[ℝ] E := mfderiv IE IE c.symm y
        Ω (c.symm y) (L (e.symm 1)) (L (e.symm Complex.I))) (extChartAt IE p p)) :
    ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R →
      (actualSurfaceFixedSet M).PairwiseDisjoint
        (fun p : M => (extChartAt IE p).symm '' closedBall (extChartAt IE p p) r) ∧
      ∀ p ∈ actualSurfaceFixedSet M, ∀ s : ℝ, 0 ≤ s → s ≤ r → ∀ t : ℝ,
        let c := extChartAt IE p
        let y := ordinaryFixedPointChartCircle p e s t
        let Y := fun (s a : ℝ) => c.symm (ordinaryFixedPointChartCircle p e s a)
        let v := (show ℝ →L[ℝ] E from mfderiv IR IE (fun u : ℝ => Y u t) s) 1
        let w := (show ℝ →L[ℝ] E from mfderiv IR IE (fun a : ℝ => Y s a) t) 1
        let k := Ω p (e.symm 1) (e.symm Complex.I)
        y ∈ c.target ∧ (Y s t) ∈ c.symm '' closedBall (c p) r ∧
        |Ω (Y s t) v w - s*k| ≤ s*ε ∧ |Ω (Y s t) v w| ≤ s*(|k|+ε) :=
  actualExcisionDisks_nativePolarDensity_common e hF Ω hSkew hCont

#print axioms raw_nativeRadianPolarSignedCoefficient
#print axioms raw_signedDensityOnSimultaneousNativeClosedDisks
end CannasHarness.Smooth.HW23ActualExcisionOmegaPolarRAW
