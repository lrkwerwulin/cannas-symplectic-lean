import CannasHarness.HW23ActualExcisionOmegaMesh

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open Set Filter Topology
open scoped Manifold ContDiff

namespace CannasHarness.Smooth.HW23ActualExcisionOmegaMeshRAW
open Cannas.ActualCoisotropicAffine
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualExcisionOmegaMesh

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem raw_actualPolarRectangleSignedNativeMesh
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (Ω : M → E →L[ℝ] E →L[ℝ] ℝ)
    (hSkew : ∀ x : M, ∀ u v : E, Ω x u v = -Ω x v u)
    (hCont : ContinuousOn (fun y : E =>
      let c := extChartAt IE p
      let D : E →L[ℝ] E := mfderiv IE IE c.symm y
      Ω (c.symm y) (D (e.symm 1)) (D (e.symm Complex.I))) (extChartAt IE p).target) :
    ∀ ε > (0 : ℝ), ∃ R > (0 : ℝ), ∀ r : ℝ, 0 < r → r < R →
      let c := extChartAt IE p
      let Y := fun s t : ℝ => c.symm (ordinaryFixedPointChartCircle p e s t)
      let density := fun s t : ℝ =>
        let v := (show ℝ →L[ℝ] E from mfderiv IR IE (fun u : ℝ => Y u t) s) 1
        let w := (show ℝ →L[ℝ] E from mfderiv IR IE (fun a : ℝ => Y s a) t) 1
        Ω (Y s t) v w
      let B := fun n : ℕ => markedEndpointSum
        (fun s => markedEndpointSum (density s) (n+1) 0 (2*Real.pi)) (n+1) 0 r
      let I := markedEndpointIntegral
        (fun s => markedEndpointIntegral (density s) 0 (2*Real.pi)) 0 r
      let k := Ω p (e.symm 1) (e.symm Complex.I)
      Tendsto B atTop (𝓝 I) ∧ |I| ≤ Real.pi*r^2*(|k|+2*ε) ∧
        |I-Real.pi*r^2*k| ≤ (2*Real.pi)*r^2*ε :=
  actualExcisionOmegaPolarEndpoint_tendsto_and_quadratic p e Ω hSkew hCont

#print axioms raw_actualPolarRectangleSignedNativeMesh
end CannasHarness.Smooth.HW23ActualExcisionOmegaMeshRAW
