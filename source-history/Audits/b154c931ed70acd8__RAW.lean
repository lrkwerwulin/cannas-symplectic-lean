import CannasHarness.HW23ActualInnerBoundaryFiniteMeshIntegral

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualBoundaryMeshIntegralRAW
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualFixedPointTangent
open CannasHarness.Smooth.HW23ActualFixedPointMixedJet
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualChartMetricContraction
open CannasHarness.Smooth.HW23ActualBoundaryTaggedLimit
open CannasHarness.Smooth.HW23ActualInnerBoundaryFiniteMeshIntegral

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [AddAction RadianCircle M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "T" => (2*Real.pi)

theorem raw_actualClockwisePrimitiveNativeMeshLimit (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (hA : ActualRadianActionSmooth (E := E) (M := M))
    (hFix : ∀ g : RadianCircle, g +ᵥ p = p)
    (hF : ({p : M | ∀ a : RadianCircle, a +ᵥ p = p} : Set M).Finite)
    (hFree : ∀ q ∉ ({p : M | ∀ a : RadianCircle, a +ᵥ p = p} : Set M),
      ∀ g : RadianCircle, g +ᵥ q = q → g = 0)
    (μ : M → ℝ) (hμ : Continuous μ)
    (G : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hG : ContinuousOn (ordinaryChartMetric p G) (extChartAt IE p).target)
    (pos : ∀ q : M, ∀ v : E, v ≠ 0 → 0 < G q v v)
    (diag : ∀ v : E, G p v v = ‖v‖^2)
    (invAt : ∀ (g : RadianCircle) (v : E),
      G p (actualFixedTangent IE p g v) (actualFixedTangent IE p g v) = G p v v) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < δ →
        let γ := fun t : ℝ => (extChartAt IE p).symm
          (extChartAt IE p p + r • e.symm (Complex.exp (Complex.I * ((-t : ℝ) : ℂ))))
        let f := fun t : ℝ =>
          let q := γ t
          let X := actualNativeRadianField (E := E) q
          let v := (show ℝ →L[ℝ] E from mfderiv IR IE γ t) 1
          Neg.neg (μ q * (G q X v / G q X X))
        ContinuousOn f (Icc 0 T) ∧
        Tendsto (fun m : ℕ => markedEndpointSum f m 0 T) atTop
          (𝓝 (markedEndpointIntegral f 0 T)) ∧
        |markedEndpointIntegral f 0 T - T * (μ p/(n : ℝ))| < ε := by
  obtain ⟨n,hn,hI⟩ :=
    actualInnerBoundary_primitiveFiniteMesh_limit p e hA hFix hF hFree μ hμ G hG pos diag invAt
  refine ⟨n,hn,?_⟩
  intro ε hε
  obtain ⟨δ,hδ,hS⟩ := hI ε hε
  refine ⟨δ,hδ,?_⟩
  intro r hr hrs
  let γ := fun t : ℝ => (extChartAt IE p).symm
    (extChartAt IE p p + r • e.symm (Complex.exp (Complex.I * ((-t : ℝ) : ℂ))))
  let f := fun t : ℝ =>
    let q := γ t
    let X := actualNativeRadianField (E := E) q
    let v := (show ℝ →L[ℝ] E from mfderiv IR IE γ t) 1
    Neg.neg (μ q * (G q X v / G q X X))
  have hf : f = actualClockwisePrimitiveCoeff p e μ G r := by
    funext t
    unfold actualClockwisePrimitiveCoeff
    dsimp only
    rw [actualNativeNormalizedCovector_apply]
    rfl
  change ContinuousOn f (Icc 0 T) ∧
    Tendsto (fun m : ℕ => markedEndpointSum f m 0 T) atTop (𝓝 (markedEndpointIntegral f 0 T)) ∧
      |markedEndpointIntegral f 0 T - T * (μ p/(n : ℝ))| < ε
  rw [hf]
  exact hS r hr hrs

#print axioms raw_actualClockwisePrimitiveNativeMeshLimit
end CannasHarness.Smooth.HW23ActualBoundaryMeshIntegralRAW
