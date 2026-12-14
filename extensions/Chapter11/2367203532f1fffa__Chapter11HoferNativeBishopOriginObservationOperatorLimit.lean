import CannasHarness.Chapter11HoferNativeBishopTrueChartObservation

/-! The actual origin derivative of the original observation, not
a surrogate projection, follows by the ordinary derivative chain
in the genuine chart and passes along the exact chosen indices. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18500000
set_option synthInstance.maxHeartbeats 1090000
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
local notation "G" => ℝ×V
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)

omit [FiniteDimensional ℝ E] in
theorem NativeBishopActualSmallSignedCRWindow.actual_origin_observer_chain_and_limit
    {j : M→V} (hj : ContMDiff IE IV ∞ j)
    {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→G}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g (0:P)}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    {φ : ℕ→ℕ} {D : P→P→L[ℝ]F}
    (hD : NativeBishopActualInteriorChartC1 0 (B.domainRadius/32)
      (fun n z=>W.chart (a n z,u n z)) (fun z=>W.chart ((g z).1,W.v z)) φ D) :
    let Ψ := nativeBishopTrueChartObservation j W.chart
    HasFDerivAt g ((fderiv ℝ Ψ (0:F)).comp (D 0)) (0:P) ∧
    Tendsto (fun n=>fderiv ℝ (fun z=>(a (φ n) z,j (u (φ n) z))) (0:P))
      atTop (𝓝 (fderiv ℝ g (0:P))) := by
  intro Ψ
  let f := fun n z=>W.chart (a n z,u n z)
  let f₀ := fun z=>W.chart ((g z).1,W.v z)
  let γ := B.domainRadius/32
  have hγ : 0<γ := div_pos B.domain_pos (by norm_num)
  have hγR : γ<B.domainRadius := by dsimp [γ]; linarith [B.domain_pos]
  have hγW : γ<W.radius := hγR.trans B.domain_inside
  have h0 : (0:P)∈ball 0 γ := mem_ball_self hγ
  have h0c := ball_subset_closedBall h0
  have hψ := native_bishop_true_chart_observation_smooth j hj W.chart W.smooth_inverse
  have he₀ : f₀ 0=(0:F) := W.anchor_coordinate
  have h00 : (0:F)∈W.chart.target := he₀ ▸ W.chart.map_source W.anchor_source
  have hψC : ContDiffAt ℝ ∞ Ψ 0 := (hψ 0 h00).contDiffAt (W.chart.open_target.mem_nhds h00)
  have hψd : DifferentiableAt ℝ Ψ 0 := hψC.differentiableAt (by simp)
  have hPsiEq : g =ᶠ[𝓝 (0:P)] Ψ∘f₀ := by
    filter_upwards [isOpen_ball.mem_nhds h0] with y hy
    have hyW : y∈closedBall 0 W.radius := ball_subset_closedBall (ball_subset_ball hγW.le hy)
    change g y=nativeBishopTrueChartObservation j W.chart (W.chart ((g y).1,W.v y))
    rw [native_bishop_true_chart_observation_on_source j W.chart _ (W.limit_true_window y hyW).1,
      W.exact_v y,Prod.mk.eta]
  have hGchain : HasFDerivAt g ((fderiv ℝ Ψ (0:F)).comp (D 0)) (0:P) := by
    have hψd' : HasFDerivAt Ψ (fderiv ℝ Ψ (0:F)) (f₀ 0) := by rw [he₀]; exact hψd.hasFDerivAt
    exact (hψd'.comp 0 (hD.actual_derivative 0 h0)).congr_of_eventuallyEq hPsiEq
  refine ⟨hGchain,?_⟩
  have hJψ : ContinuousAt (fderiv ℝ Ψ) (0:F) :=
    ((hψ.of_le (show (1:ℕ∞ω)≤∞ by simp)).continuousOn_fderiv_of_isOpen W.chart.open_target
      (by rfl) _ h00).continuousAt (W.chart.open_target.mem_nhds h00)
  have hF₀ : Tendsto (fun n=>f (φ n) (0:P)) atTop (𝓝 (0:F)) :=
    he₀ ▸ hD.actual_value_limit.tendsto_at h0c
  have hDψ : Tendsto (fun n=>fderiv ℝ Ψ (f (φ n) (0:P))) atTop (𝓝 (fderiv ℝ Ψ (0:F))) :=
    hJψ.tendsto.comp hF₀
  have hDf : Tendsto (fun n=>fderiv ℝ (f (φ n)) (0:P)) atTop (𝓝 (D 0)) :=
    hD.actual_operator_limit.tendsto_at h0c
  have hComp : Continuous (fun z : (F→L[ℝ]G)×(P→L[ℝ]F)=>z.1.comp z.2) :=
    continuous_fst.clm_comp continuous_snd
  have hT : Tendsto (fun n=>(fderiv ℝ Ψ (f (φ n) (0:P))).comp (fderiv ℝ (f (φ n)) (0:P)))
      atTop (𝓝 ((fderiv ℝ Ψ (0:F)).comp (D 0))) :=
    hComp.continuousAt.tendsto.comp (hDψ.prodMk_nhds hDf)
  rw [hGchain.fderiv]
  apply hT.congr'
  have hRows := hD.strict_subsequence.tendsto_atTop.eventually B.same_actual_rows
  filter_upwards [hRows] with n hn
  have h0R : (0:P)∈ball 0 B.domainRadius := mem_ball_self B.domain_pos
  have h0chart : f (φ n) 0∈W.chart.target := W.chart.map_source
    (hn.2.1 0 (ball_subset_closedBall h0R)).1
  have hΨn : DifferentiableAt ℝ Ψ (f (φ n) 0) :=
    ((hψ _ h0chart).contDiffAt (W.chart.open_target.mem_nhds h0chart)).differentiableAt (by simp)
  have hF : DifferentiableAt ℝ (f (φ n)) (0:P) :=
    ((hn.2.2.1 0 h0R).contDiffAt (isOpen_ball.mem_nhds h0R)).differentiableAt (by simp)
  have hLoc : (fun z=>(a (φ n) z,j (u (φ n) z))) =ᶠ[𝓝 (0:P)] Ψ∘f (φ n) := by
    filter_upwards [isOpen_ball.mem_nhds h0R] with y hy
    change (a (φ n) y,j (u (φ n) y))=Ψ (W.chart (a (φ n) y,u (φ n) y))
    exact (native_bishop_true_chart_observation_on_source j W.chart _
      (hn.2.1 y (ball_subset_closedBall hy)).1).symm
  exact ((hΨn.hasFDerivAt.comp 0 hF.hasFDerivAt).congr_of_eventuallyEq hLoc).fderiv.symm

#print axioms NativeBishopActualSmallSignedCRWindow.actual_origin_observer_chain_and_limit
end CannasHarness.Smooth.Ch11HoferNativeBubble
