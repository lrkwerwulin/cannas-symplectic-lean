import CannasHarness.Chapter11HoferNativeBishopGivenFarC0WholePlaneC1
import CannasHarness.Chapter11HoferNativeBubbleFirstJets

/-! Recover actual local target chart jets from the same genuine
observed operators, using the literal local affine projection
already identified on each full original target chart source. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16800000
set_option synthInstance.maxHeartbeats 1080000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "Y" => ℝ×V

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem NativeBishopActualProjectedC0Window.actual_coordinate_first_jets_at_center
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→Y} {x : P}
    (W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x)
    (hDiff : DifferentiableAt ℝ g x) (G : ℝ)
    (hOrig : ∀ n z,z∈U n→DifferentiableAt ℝ (fun y=>(a n y,j (u n y))) z ∧
      ‖fderiv ℝ (fun y=>(a n y,j (u n y))) z‖≤G)
    (hObsD : Tendsto (fun n=>fderiv ℝ (fun y=>(a n y,j (u n y))) x) atTop (𝓝 (fderiv ℝ g x))) :
    let f := fun n z=>W.chart (a n z,u n z)
    let f₀ := fun z=>W.chart ((g z).1,W.v z)
    f₀ x∈W.chart.target ∧ DifferentiableAt ℝ f₀ x ∧
    (∀ᶠ n in atTop,f n x∈W.chart.target ∧ DifferentiableAt ℝ (f n) x) ∧
    Tendsto (fun n=>f n x) atTop (𝓝 (f₀ x)) ∧
    Tendsto (fun n=>fderiv ℝ (f n) x) atTop (𝓝 (fderiv ℝ f₀ x)) := by
  intro f f₀
  let D := (ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection
  let obs := fun n z=>(a n z,j (u n z))
  have hx : x∈ball x W.radius := mem_ball_self W.radius_pos
  have hxC := ball_subset_closedBall hx
  have hF₀ : f₀ =ᶠ[𝓝 x] fun z=>D (g z-g x) := by
    filter_upwards [isOpen_ball.mem_nhds hx] with z hz
    have h := W.exact_forward _ (W.limit_true_window z (ball_subset_closedBall hz)).1
    change f₀ z=D (((g z).1,j (W.v z))-g x) at h
    rw [W.exact_v z,Prod.mk.eta] at h
    exact h
  have hFD : HasFDerivAt f₀ (D.comp (fderiv ℝ g x)) x :=
    (D.hasFDerivAt.comp x (hDiff.hasFDerivAt.sub_const (g x))).congr_of_eventuallyEq hF₀
  have hCap := W.actual_coordinate_derivative_cap G hOrig
  refine ⟨W.chart.map_source W.anchor_source,hFD.differentiableAt,?_,
    W.actual_coordinate_value_limit.tendsto_at hxC,?_⟩
  · filter_upwards [W.same_true_windows,hCap] with n hn hc
    exact ⟨W.chart.map_source (hn.2 x hxC).1,(hc x hx).1.differentiableAt⟩
  · have hC : Continuous (fun L : P→L[ℝ]Y=>D.comp L) := continuous_const.clm_comp continuous_id
    rw [hFD.fderiv]
    apply (hC.continuousAt.tendsto.comp hObsD).congr'
    filter_upwards [hCap] with n hn
    exact (hn x hx).1.fderiv.symm

#print axioms NativeBishopActualProjectedC0Window.actual_coordinate_first_jets_at_center
end CannasHarness.Smooth.Ch11HoferNativeBubble
