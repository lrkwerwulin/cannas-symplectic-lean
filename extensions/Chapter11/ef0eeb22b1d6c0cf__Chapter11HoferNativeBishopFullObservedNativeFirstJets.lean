import CannasHarness.Chapter11HoferNativeBishopInverseTargetActualTangentLimit

/-! The globally convergent observed values and operators come
from true local inverse charts. They therefore supply exactly
the native tangent-bundle and real height first jets used by the
original cutoff density, on the same entire row family. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19300000
set_option synthInstance.maxHeartbeats 1130000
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
local notation "IE" => 𝓘(ℝ,E)
local notation "IF" => 𝓘(ℝ,F)

theorem native_bishop_full_observation_gives_actual_native_first_jets
    {j : M→V} (hInj : Injective j)
    {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→Y}
    {v : P→M} {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
    (hWhole : NativeBishopActualWholePlaneC1 (E:=E) j u a U g v α X J)
    (hW : ∀ x : P,Nonempty (NativeBishopActualProjectedC0Window (E:=E) j u a U g x))
    (G : ℝ)
    (hOrig : ∀ n z,z∈U n→DifferentiableAt ℝ (fun y=>(a n y,j (u n y))) z ∧
      ‖fderiv ℝ (fun y=>(a n y,j (u n y))) z‖≤G) :
    NativeBubbleFirstJets (E:=E) u a v (fun z=>(g z).1) := by
  let b := fun z=>(g z).1
  have hObsD (z : P) : Tendsto (fun n=>fderiv ℝ (fun y=>(a n y,j (u n y))) z)
      atTop (𝓝 (fderiv ℝ g z)) :=
    (hWhole.observed_operators_compact ({z}:Set P) isCompact_singleton).tendsto_at (mem_singleton z)
  have hHeight (z : P) : Tendsto (fun n=>a n z) atTop (𝓝 (b z)) :=
    continuous_fst.continuousAt.tendsto.comp
      ((hWhole.observed_values_compact ({z}:Set P) isCompact_singleton).tendsto_at (mem_singleton z))
  have hJets (z e : P) :
      Tendsto (fun n=>fderiv ℝ (a n) z e) atTop (𝓝 (fderiv ℝ b z e)) ∧
      Tendsto (fun n=>nativeBubbleDirection (E:=E) (u n) z e)
        atTop (𝓝 (nativeBubbleDirection (E:=E) v z e)) := by
    obtain ⟨W⟩ := hW z
    let f := fun n y=>W.chart (a n y,u n y)
    let f₀ := fun y=>W.chart ((g y).1,W.v y)
    let u₀ := fun t=>(W.chart.symm t).2
    let a₀ := fun t=>(W.chart.symm t).1
    have hV (y : P) : W.v y=v y := hInj ((W.exact_v y).trans (hWhole.actual_observation y).symm)
    have hd := W.actual_coordinate_first_jets_at_center
      (hWhole.observed_C1.differentiable one_ne_zero z) G hOrig (hObsD z)
    have hu₀ : ContMDiffOn IF IE ∞ u₀ W.chart.target :=
      contMDiff_snd.comp_contMDiffOn W.smooth_inverse
    have ha₀ : ContDiffOn ℝ ∞ a₀ W.chart.target :=
      (contMDiff_fst.comp_contMDiffOn W.smooth_inverse).contDiffOn
    have hN : ∀ᶠ y in 𝓝 z,y∈ball z W.radius := isOpen_ball.mem_nhds (mem_ball_self W.radius_pos)
    have hU₀ : v =ᶠ[𝓝 z] u₀∘f₀ := by
      filter_upwards [hN] with y hy
      have h := W.chart.left_inv (W.limit_true_window y (ball_subset_closedBall hy)).1
      exact (hV y).symm.trans (congrArg (fun p : ℝ×M=>p.2) h).symm
    have hA₀ : b =ᶠ[𝓝 z] a₀∘f₀ := by
      filter_upwards [hN] with y hy
      have h := W.chart.left_inv (W.limit_true_window y (ball_subset_closedBall hy)).1
      exact (congrArg (fun p : ℝ×M=>p.1) h).symm
    have hLate : ∀ᶠ n in atTop, f n z∈W.chart.target ∧ DifferentiableAt ℝ (f n) z ∧
        u n =ᶠ[𝓝 z] u₀∘f n ∧ a n =ᶠ[𝓝 z] a₀∘f n := by
      filter_upwards [hd.2.2.1,W.same_true_windows] with n hn hw
      refine ⟨hn.1,hn.2,?_,?_⟩
      · filter_upwards [hN] with y hy
        exact (congrArg (fun p : ℝ×M=>p.2)
          (W.chart.left_inv (hw.2 y (ball_subset_closedBall hy)).1)).symm
      · filter_upwards [hN] with y hy
        exact (congrArg (fun p : ℝ×M=>p.1)
          (W.chart.left_inv (hw.2 y (ball_subset_closedBall hy)).1)).symm
    exact native_bishop_actual_chart_inverse_true_first_jets W.chart.open_target u₀ a₀ hu₀ ha₀
      f f₀ u a v b z e hd.1 hd.2.1 hU₀ hA₀ hLate hd.2.2.2.1 hd.2.2.2.2
  exact ⟨hHeight,fun z e=>(hJets z e).1,fun z e=>(hJets z e).2⟩

#print axioms native_bishop_full_observation_gives_actual_native_first_jets
end CannasHarness.Smooth.Ch11HoferNativeBubble
