import CannasHarness.Chapter11HoferNativeBishopLocalFullOperatorUniqueness

/-! In every genuine interior target chart the true C1 coordinate
limit gives the original native curve and observer on the entire
open window. The same equality of germs supplies true derivative
identities for all sufficiently late original rows there. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18600000
set_option synthInstance.maxHeartbeats 1100000
noncomputable section
open Set Filter Metric Function Manifold Bundle Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "F" => ℝ×E
local notation "G" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
local notation "IP" => 𝓘(ℝ,P)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE

theorem NativeBishopActualSmallSignedCRWindow.actual_observation_and_native_C1_all_inner_points
    {j : M→V} (hj : ContMDiff IE IV ∞ j)
    {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→G} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hC1 : ContDiffOn ℝ 1 (fun z=>W.chart ((g z).1,W.v z)) (ball x (B.domainRadius/32))) :
    let Ψ := nativeBishopTrueChartObservation j W.chart
    let f₀ := fun z=>W.chart ((g z).1,W.v z)
    let γ := B.domainRadius/32
    ContDiffOn ℝ 1 g (ball x γ) ∧
    ContMDiffOn IP IC 1 (fun z=>((g z).1,W.v z)) (ball x γ) ∧
    ∀ z∈ball x γ,
      fderiv ℝ g z=(fderiv ℝ Ψ (f₀ z)).comp (fderiv ℝ f₀ z) := by
  intro Ψ f₀ γ
  let c := fun z=>((g z).1,W.v z)
  have hγR : γ<B.domainRadius := by dsimp [γ]; linarith [B.domain_pos]
  have hγW : γ<W.radius := hγR.trans B.domain_inside
  have hSrc (z : P) (hz : z∈ball x γ) : c z∈W.chart.source :=
    (W.limit_true_window z (ball_subset_closedBall (ball_subset_ball hγW.le hz))).1
  have hTar : MapsTo f₀ (ball x γ) W.chart.target := fun z hz=>W.chart.map_source (hSrc z hz)
  have hNat : EqOn c (W.chart.symm∘f₀) (ball x γ) := by
    intro z hz
    exact (W.chart.left_inv (hSrc z hz)).symm
  have hEq : EqOn g (Ψ∘f₀) (ball x γ) := by
    intro z hz
    change g z=nativeBishopTrueChartObservation j W.chart (W.chart ((g z).1,W.v z))
    have hZ := native_bishop_true_chart_observation_on_source j W.chart ((g z).1,W.v z) (hSrc z hz)
    rw [W.exact_v z,Prod.mk.eta] at hZ
    exact hZ.symm
  have hψ := native_bishop_true_chart_observation_smooth j hj W.chart W.smooth_inverse
  have hOne : (1:ℕ∞ω)≤∞ := by simp
  have hψ₁ := hψ.of_le hOne
  have hN := (W.smooth_inverse.of_le hOne).comp hC1.contMDiffOn hTar
  have hObs := hψ₁.comp hC1 hTar
  refine ⟨hObs.congr hEq,hN.congr hNat,?_⟩
  intro z hz
  have hdΨ : DifferentiableAt ℝ Ψ (f₀ z) :=
    ((hψ₁ _ (hTar hz)).contDiffAt (W.chart.open_target.mem_nhds (hTar hz))).differentiableAt one_ne_zero
  have hdF : DifferentiableAt ℝ f₀ z := ((hC1 z hz).contDiffAt
    (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  have hEv : g =ᶠ[𝓝 z] Ψ∘f₀ := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact hEq hy
  exact ((hdΨ.hasFDerivAt.comp z hdF.hasFDerivAt).congr_of_eventuallyEq hEv).fderiv

theorem NativeBishopActualSmallSignedCRWindow.same_rows_actual_observation_chain_on_inner
    {j : M→V} (hj : ContMDiff IE IV ∞ j)
    {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→G} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η) :
    let Ψ := nativeBishopTrueChartObservation j W.chart
    let f := fun n z=>W.chart (a n z,u n z)
    let obs := fun n z=>(a n z,j (u n z))
    ∀ᶠ n in atTop,∀ z∈ball x B.domainRadius,
      fderiv ℝ (obs n) z=(fderiv ℝ Ψ (f n z)).comp (fderiv ℝ (f n) z) := by
  intro Ψ f obs
  have hψ := native_bishop_true_chart_observation_smooth j hj W.chart W.smooth_inverse
  filter_upwards [B.same_actual_rows] with n hn
  intro z hz
  have hSrc (y : P) (hy : y∈ball x B.domainRadius) : (a n y,u n y)∈W.chart.source :=
    (hn.2.1 y (ball_subset_closedBall hy)).1
  have hTar : f n z∈W.chart.target := W.chart.map_source (hSrc z hz)
  have hdΨ : DifferentiableAt ℝ Ψ (f n z) :=
    ((hψ _ hTar).contDiffAt (W.chart.open_target.mem_nhds hTar)).differentiableAt (by simp)
  have hdF : DifferentiableAt ℝ (f n) z :=
    ((hn.2.2.1 z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
  have hEv : obs n =ᶠ[𝓝 z] Ψ∘f n := by
    filter_upwards [isOpen_ball.mem_nhds hz] with y hy
    exact (native_bishop_true_chart_observation_on_source j W.chart _ (hSrc y hy)).symm
  exact ((hdΨ.hasFDerivAt.comp z hdF.hasFDerivAt).congr_of_eventuallyEq hEv).fderiv

#print axioms NativeBishopActualSmallSignedCRWindow.actual_observation_and_native_C1_all_inner_points
#print axioms NativeBishopActualSmallSignedCRWindow.same_rows_actual_observation_chain_on_inner
end CannasHarness.Smooth.Ch11HoferNativeBubble
