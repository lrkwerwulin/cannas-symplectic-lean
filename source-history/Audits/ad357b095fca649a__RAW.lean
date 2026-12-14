import CannasHarness.Chapter23ActualShortCircleOrbitIFTGraph

set_option autoImplicit false
set_option warningAsError true
open Set Function
open scoped Manifold ContDiff Topology
namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem literal_actual_short_radian_orbit_ambient_graph {E M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction (AddCircle (2 * Real.pi)) M] [ContinuousVAdd (AddCircle (2 * Real.pi)) M]
    (hA : ContMDiff ((𝓘(ℝ,ℝ)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun z : ℝ × M => (z.1 : AddCircle (2 * Real.pi)) +ᵥ z.2))
    (x : M) [Finite (AddAction.stabilizer (AddCircle (2 * Real.pi)) x)] (t : ℝ) :
    let c : ℝ → M := fun u => (u : AddCircle (2 * Real.pi)) +ᵥ x
    let e := extChartAt 𝓘(ℝ,E) (c t)
    let γ := e ∘ c
    ∃ (V : Set M) (B : Set ℝ) (L : E →L[ℝ] ℝ) (G : ℝ → E),
      IsOpen V ∧ c t ∈ V ∧ V ⊆ (chartAt E (c t)).source ∧
      IsOpen B ∧ 0 ∈ B ∧ ContDiffOn ℝ ∞ G B ∧ G 0 = 0 ∧
      L (fderiv ℝ γ t 1) = 1 ∧
      fderiv ℝ (fun u => L (γ u - γ t)) t = ContinuousLinearMap.id ℝ ℝ ∧
      (∀ b ∈ B, L (G b) = 0) ∧
      e '' (V ∩ AddAction.orbit (AddCircle (2 * Real.pi)) x) =
        (fun b : ℝ => γ t + b • (fderiv ℝ γ t 1) + G b) '' B := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  obtain ⟨D,V,hVo,hVt,hVs,hG⟩ :=
    actual_shortOrbit_nativeGraph_ambient_intersection (2 * Real.pi) hp hA x t
  let c := shortCircleOrbitInRealChart (2 * Real.pi) hp x t
  let γ := actualShortOrbitAmbientCoordinateCurve (E:=E) (2 * Real.pi) hp x t
  have hEq : (D.parameter : ℝ → ℝ) = (fun u => D.readout (γ u - γ t)) :=
    funext D.parameter_apply
  have hd : fderiv ℝ (fun u => D.readout (γ u - γ t)) t = ContinuousLinearMap.id ℝ ℝ := by
    rw [← hEq]
    exact D.parameter_deriv
  have hRes :
      IsOpen V ∧ c t ∈ V ∧ V ⊆ (chartAt E (c t)).source ∧
      IsOpen D.baseWindow ∧ 0 ∈ D.baseWindow ∧
      ContDiffOn ℝ ∞ D.graph D.baseWindow ∧ D.graph 0 = 0 ∧
      D.readout (fderiv ℝ γ t 1) = 1 ∧
      fderiv ℝ (fun u => D.readout (γ u - γ t)) t = ContinuousLinearMap.id ℝ ℝ ∧
      (∀ b ∈ D.baseWindow, D.readout (D.graph b) = 0) ∧
      (extChartAt 𝓘(ℝ,E) (c t)) '' (V ∩ AddAction.orbit (AddCircle (2 * Real.pi)) x) =
        (fun b : ℝ => γ t + b • (fderiv ℝ γ t 1) + D.graph b) '' D.baseWindow :=
    ⟨hVo,hVt,hVs,D.base_open,D.base_center,D.graph_smooth,
      D.graph_center,D.readout_velocity,hd,D.graph_vertical,hG⟩
  refine ⟨V,D.baseWindow,D.readout,D.graph,?_⟩
  simp only [c, γ, actualShortOrbitAmbientCoordinateCurve,
    shortCircleOrbitInRealChart_eq_lift] at hRes
  unfold actualLiftedOrbitCurve at hRes
  exact hRes

#print axioms literal_actual_short_radian_orbit_ambient_graph
end CannasHarness.Raw
