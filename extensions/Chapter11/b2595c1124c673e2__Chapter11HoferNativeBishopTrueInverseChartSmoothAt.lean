import CannasHarness.Chapter11HoferNativeBishopSameActualWordLocalSmoothness
import CannasHarness.Chapter11HoferNativeBishopTrueWindowObservationChain

/-! Transfer the actual chart-center smoothness through the true
inverse partial chart and genuine observation, as identities of
germs of the very same native and observed limits. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1200000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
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

theorem NativeBishopActualSmallSignedCRWindow.true_observation_native_smooth_at_same_center
    {j : M→V} (hj : ContMDiff IE IV ∞ j)
    {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→Y} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    ContDiffAt ℝ ∞ g x ∧ ContMDiffAt IP IC ∞ (fun z=>((g z).1,W.v z)) x := by
  let c := fun z=>((g z).1,W.v z)
  let f₀ := fun z=>W.chart (c z)
  let Ψ := nativeBishopTrueChartObservation j W.chart
  let r := B.domainRadius/512
  have hr : 0<r := div_pos B.domain_pos (by norm_num)
  have hrB : r<B.domainRadius := by dsimp [r]; linarith [B.domain_pos]
  have hrW : r<W.radius := hrB.trans B.domain_inside
  have hSrc (z : P) (hz : z∈ball x r) : c z∈W.chart.source :=
    (W.limit_true_window z (ball_subset_closedBall (ball_subset_ball hrW.le hz))).1
  have hTar : f₀ x∈W.chart.target := W.chart.map_source (hSrc x (mem_ball_self hr))
  have hObsGerm : g =ᶠ[𝓝 x] Ψ∘f₀ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    have ha := native_bishop_true_chart_observation_on_source j W.chart (c z) (hSrc z hz)
    change Ψ (f₀ z)=((g z).1,j (W.v z)) at ha
    rw [W.exact_v z,Prod.mk.eta] at ha
    exact ha.symm
  have hNatGerm : c =ᶠ[𝓝 x] W.chart.symm∘f₀ := by
    filter_upwards [isOpen_ball.mem_nhds (mem_ball_self hr)] with z hz
    exact (W.chart.left_inv (hSrc z hz)).symm
  have hf : ContDiffAt ℝ ∞ f₀ x := B.actual_same_chart_limit_smooth_at_center hη
  have hOp := W.chart.open_target.mem_nhds hTar
  have hΨ : ContDiffAt ℝ ∞ Ψ (f₀ x) :=
    (native_bishop_true_chart_observation_smooth j hj W.chart W.smooth_inverse).contDiffAt hOp
  have hInv : ContMDiffAt 𝓘(ℝ,F) IC ∞ W.chart.symm (f₀ x) := W.smooth_inverse.contMDiffAt hOp
  exact ⟨(hΨ.comp x hf).congr_of_eventuallyEq hObsGerm,
    (hInv.comp x hf.contMDiffAt).congr_of_eventuallyEq hNatGerm⟩

#print axioms NativeBishopActualSmallSignedCRWindow.true_observation_native_smooth_at_same_center
end CannasHarness.Smooth.Ch11HoferNativeBubble
