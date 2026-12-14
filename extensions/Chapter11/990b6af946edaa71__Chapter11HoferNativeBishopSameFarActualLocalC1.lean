import CannasHarness.Chapter11HoferNativeBishopActualInteriorC1Ascoli

/-! Actual local C¹ extraction from the original far-depth C0
diagonal, in the same genuine chart and for its same signed
coefficient. No claim about global plane extraction or nonzero
jet is made here. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 17500000
set_option synthInstance.maxHeartbeats 1150000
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
local notation "L" => P→L[ℝ]F

theorem NativeBishopActualSmallSignedCRWindow.same_real_chart_local_C1_limit
    {j : M→V} {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→ℝ×V} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let A := nativeBishopActualChartCylindricalJ α X J W.chart
    let f := fun n z=>W.chart (a n z,u n z)
    let f₀ := fun z=>W.chart ((g z).1,W.v z)
    let γ := B.domainRadius/32
    ∃ (φ : ℕ→ℕ) (D : P→L),
      NativeBishopActualInteriorChartC1 x γ f f₀ φ D ∧
      (∀ z∈closedBall x γ,f₀ z∈closedBall (0:F) (B.targetRadius/2)) ∧
      ∀ z∈ball x γ,fderiv ℝ f₀ z domainT=A (f₀ z) (fderiv ℝ f₀ z domainS) := by
  intro A f f₀ γ
  let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
  have hγR : γ<B.domainRadius := by dsimp [γ]; linarith [B.domain_pos]
  have hsub : closedBall x γ⊆ball x B.domainRadius := closedBall_subset_ball hγR
  obtain ⟨L₀,_hL₀,hMod⟩ := B.same_actual_derivative_holder hη
  have hC0 : TendstoUniformlyOn f f₀ atTop (closedBall x γ) :=
    B.coordinate_C0.mono (closedBall_subset_closedBall hγR.le)
  have hLate : ∀ᶠ n in atTop,
      ContinuousOn (fderiv ℝ (f n)) (closedBall x γ) ∧
      (∀ z∈closedBall x γ,DifferentiableAt ℝ (f n) z ∧ ‖fderiv ℝ (f n) z‖≤G) ∧
      (∀ z w : P,z∈closedBall x γ→w∈closedBall x γ→
        ‖fderiv ℝ (f n) z-fderiv ℝ (f n) w‖≤L₀*Real.sqrt (dist z w)) := by
    filter_upwards [B.same_actual_rows,hMod] with n hn hm
    refine ⟨((hn.2.2.1.of_le (show (1:ℕ∞ω)≤∞ by simp)).continuousOn_fderiv_of_isOpen
      isOpen_ball (by rfl)).mono hsub,?_,hm⟩
    intro z hz
    exact ⟨((hn.2.2.1 z (hsub hz)).contDiffAt (isOpen_ball.mem_nhds (hsub hz))).differentiableAt (by simp),
      (hn.2.2.2 z (hsub hz)).1⟩
  obtain ⟨φ,D,hD⟩ := native_bishop_CR_fixed_window_C1_of_actual_operator_modulus x γ f f₀ G L₀ hC0 hLate
  have hImg : ∀ z∈closedBall x γ,f₀ z∈closedBall (0:F) (B.targetRadius/2) := by
    intro z hz
    apply isClosed_closedBall.mem_of_tendsto (hD.actual_value_limit.tendsto_at hz)
    have hRows := hD.strict_subsequence.tendsto_atTop.eventually B.same_actual_rows
    filter_upwards [hRows] with n hn
    exact (hn.2.1 z (closedBall_subset_closedBall hγR.le hz)).2
  refine ⟨φ,D,hD,hImg,?_⟩
  intro z hz
  have hzS := ball_subset_closedBall hz
  have hZ := B.target_actual (closedBall_subset_closedBall (half_le_self B.target_pos.le) (hImg z hzS))
  have hA : ContinuousAt A (f₀ z) := (B.coefficient_smooth.continuousOn _ hZ).continuousAt
    (((nativeHoferTargetExit (E:=E) (W.v x)).trans W.chart).open_target.mem_nhds hZ)
  have hCoeff : Tendsto (fun n=>A (f (φ n) z)) atTop (𝓝 (A (f₀ z))) :=
    hA.tendsto.comp (hD.actual_value_limit.tendsto_at hzS)
  have hDaxis (e : P) : Tendsto (fun n=>fderiv ℝ (f (φ n)) z e) atTop (𝓝 (fderiv ℝ f₀ z e)) := by
    rw [(hD.actual_derivative z hz).fderiv]
    exact ((ContinuousLinearMap.apply ℝ F e).continuous.continuousAt.tendsto).comp
      (hD.actual_operator_limit.tendsto_at hzS)
  have hApp : Continuous (fun r : (F→L[ℝ]F)×F=>r.1 r.2) := continuous_fst.clm_apply continuous_snd
  have hR : Tendsto (fun n=>A (f (φ n) z) (fderiv ℝ (f (φ n)) z domainS)) atTop
      (𝓝 (A (f₀ z) (fderiv ℝ f₀ z domainS))) :=
    hApp.continuousAt.tendsto.comp (hCoeff.prodMk_nhds (hDaxis domainS))
  apply tendsto_nhds_unique (hDaxis domainT)
  apply hR.congr'
  have hRows := hD.strict_subsequence.tendsto_atTop.eventually B.same_actual_rows
  filter_upwards [hRows] with n hn
  exact ((hn.2.2.2 z (hsub hzS)).2.1).symm

#print axioms NativeBishopActualSmallSignedCRWindow.same_real_chart_local_C1_limit
end CannasHarness.Smooth.Ch11HoferNativeBubble
