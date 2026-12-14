import CannasHarness.Chapter11HoferNativeBishopFullCoordinateC2Uniqueness
import CannasHarness.Chapter11HoferNativeBishopTrueWindowObservationChain

/-! The very same observable limit and actual manifold lift are C²
on every true inner chart window. No auxiliary member or extension
of the lift is used where the native chart is not defined. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19600000
set_option synthInstance.maxHeartbeats 1190000
noncomputable section
open Set Filter Function Metric Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "Y" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,P)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE

theorem NativeBishopActualSmallSignedCRWindow.actual_observation_and_native_C2_all_inner_points
    {j : M→V} (hj : ContMDiff IE IV ∞ j)
    {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→Y} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let r := B.domainRadius/512
    ContDiffOn ℝ 2 g (ball x r) ∧
      ContMDiffOn IP IC 2 (fun z=>((g z).1,W.v z)) (ball x r) := by
  intro r
  let Ψ := nativeBishopTrueChartObservation j W.chart
  let c := fun z=>((g z).1,W.v z)
  let f₀ := fun z=>W.chart (c z)
  have hC₂ : ContDiffOn ℝ 2 f₀ (ball x r) := (B.same_full_window_coordinate_C2 hη).1
  have hrR : r<B.domainRadius := by dsimp [r]; linarith [B.domain_pos]
  have hrW : r<W.radius := hrR.trans B.domain_inside
  have hSrc (z : P) (hz : z∈ball x r) : c z∈W.chart.source :=
    (W.limit_true_window z (ball_subset_closedBall (ball_subset_ball hrW.le hz))).1
  have hTar : MapsTo f₀ (ball x r) W.chart.target := fun z hz=>W.chart.map_source (hSrc z hz)
  have hNat : EqOn c (W.chart.symm∘f₀) (ball x r) :=
    fun z hz=>(W.chart.left_inv (hSrc z hz)).symm
  have hEq : EqOn g (Ψ∘f₀) (ball x r) := by
    intro z hz
    have hZ := native_bishop_true_chart_observation_on_source j W.chart (c z) (hSrc z hz)
    change Ψ (f₀ z)=((g z).1,j (W.v z)) at hZ
    rw [W.exact_v z,Prod.mk.eta] at hZ
    exact hZ.symm
  have hψ := native_bishop_true_chart_observation_smooth j hj W.chart W.smooth_inverse
  have hTwo : (2:ℕ∞ω)≤∞ := WithTop.coe_le_coe.mpr (show (2:ℕ∞)≤⊤ from le_top)
  have hObs := (hψ.of_le hTwo).comp hC₂ hTar
  have hNative := (W.smooth_inverse.of_le hTwo).comp hC₂.contMDiffOn hTar
  exact ⟨hObs.congr hEq,hNative.congr hNat⟩

#print axioms NativeBishopActualSmallSignedCRWindow.actual_observation_and_native_C2_all_inner_points
end CannasHarness.Smooth.Ch11HoferNativeBubble
