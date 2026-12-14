import CannasHarness.Chapter11HoferNativeBishopTrueWindowObservationChain

/-! Strong observable derivative convergence on every strict
smaller closed window. The original C0 sequence itself suffices,
because chart gradients have a unique possible accumulation
point, and the genuine smooth inverse-chart observation composes
uniformly on the actual compact target and operator buffers. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1120000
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
local notation "L" => P→L[ℝ]F
local notation "O" => F→L[ℝ]Y

theorem NativeBishopActualSmallSignedCRWindow.same_full_window_c1_and_observed_derivatives
    {j : M→V} (hj : ContMDiff IE IV ∞ j)
    {u : ℕ→P→M} {a : ℕ→P→ℝ} {U : ℕ→Set P} {g : P→Y} {x : P}
    {W : NativeBishopActualProjectedC0Window (E:=E) j u a U g x}
    {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E} {η : ℝ}
    (B : NativeBishopActualSmallSignedCRWindow W α X J η)
    (hη : η≤nativeBishopCRFrozenEpsilon (Module.finBasis ℝ F)
      (nativeBishopActualChartCylindricalJ α X J W.chart 0)) :
    let γ := B.domainRadius/32
    let obs := fun n z=>(a n z,j (u n z))
    ContDiffOn ℝ 1 g (ball x γ) ∧
    ContMDiffOn IP IC 1 (fun z=>((g z).1,W.v z)) (ball x γ) ∧
    ∀ b<γ,TendstoUniformlyOn (fun n=>fderiv ℝ (obs n)) (fderiv ℝ g) atTop (closedBall x b) := by
  intro γ obs
  let Ψ := nativeBishopTrueChartObservation j W.chart
  let f := fun n z=>W.chart (a n z,u n z)
  let f₀ := fun z=>W.chart ((g z).1,W.v z)
  let G := ‖(ContinuousLinearMap.id ℝ ℝ).prodMap W.leftProjection‖*4
  let T := closedBall (0:F) (B.targetRadius/2)
  have hγR : γ<B.domainRadius := by dsimp [γ]; linarith [B.domain_pos]
  have hsub : closedBall x γ⊆ball x B.domainRadius := closedBall_subset_ball hγR
  obtain ⟨L₀,_,hMod⟩ := B.same_actual_derivative_holder hη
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
  obtain ⟨hF, hD⟩ := native_bishop_CR_all_actual_operator_convergence_on_smaller x γ f f₀ G L₀ hC0 hLate
  have hTrans := B.actual_observation_and_native_C1_all_inner_points hj hF
  refine ⟨hTrans.1,hTrans.2.1,?_⟩
  intro b hb
  let S := closedBall x b
  have hBγ : S⊆closedBall x γ := closedBall_subset_closedBall hb.le
  have hIγ : S⊆ball x γ := closedBall_subset_ball hb
  have hFd := hD b hb
  have hFv : TendstoUniformlyOn f f₀ atTop S := hC0.mono hBγ
  have htLate : ∀ᶠ n in atTop,∀ z∈S,f n z∈T := by
    filter_upwards [B.same_actual_rows] with n hn
    intro z hz
    exact (hn.2.1 z (closedBall_subset_closedBall hγR.le (hBγ hz))).2
  have ht₀ (z : P) (hz : z∈S) : f₀ z∈T :=
    isClosed_closedBall.mem_of_tendsto (hFv.tendsto_at hz) (htLate.mono (fun _ hn=>hn z hz))
  have hQT : T⊆W.chart.target := fun _ hz=>
    (B.target_actual (closedBall_subset_closedBall (half_le_self B.target_pos.le) hz)).1
  have hψ := native_bishop_true_chart_observation_smooth j hj W.chart W.smooth_inverse
  have hψd : ContinuousOn (fderiv ℝ Ψ) T :=
    ((hψ.of_le (show (1:ℕ∞ω)≤∞ by simp)).continuousOn_fderiv_of_isOpen W.chart.open_target (by rfl)).mono hQT
  have hTC : IsCompact T := isCompact_closedBall _ _
  have hUψ := hTC.uniformContinuousOn_of_continuous hψd
  have hψT : TendstoUniformlyOn (fun n z=>fderiv ℝ Ψ (f n z))
      (fun z=>fderiv ℝ Ψ (f₀ z)) atTop S :=
    UniformContinuousOn.comp_tendstoUniformlyOn_eventually htLate ht₀ hUψ hFv
  let TC := (fderiv ℝ Ψ) '' T
  let DC := closedBall (0:L) G
  have hDC : IsCompact DC := isCompact_closedBall _ _
  have hTC' : IsCompact TC := hTC.image_of_continuousOn hψd
  have hdLate : ∀ᶠ n in atTop,∀ z∈S,fderiv ℝ (f n) z∈DC := by
    filter_upwards [hLate] with n hn
    intro z hz
    exact mem_closedBall_zero_iff.mpr ((hn.2.1 z (hBγ hz)).2)
  have hd₀ (z : P) (hz : z∈S) : fderiv ℝ f₀ z∈DC :=
    isClosed_closedBall.mem_of_tendsto (hFd.tendsto_at hz) (hdLate.mono (fun _ hn=>hn z hz))
  have hPair : TendstoUniformlyOn (fun n z=>(fderiv ℝ Ψ (f n z),fderiv ℝ (f n) z))
      (fun z=>(fderiv ℝ Ψ (f₀ z),fderiv ℝ f₀ z)) atTop S := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hψT ε hε,
      Metric.tendstoUniformlyOn_iff.mp hFd ε hε] with n hn hm z hz
    exact max_lt (hn z hz) (hm z hz)
  have hPairLate : ∀ᶠ n in atTop,∀ z∈S,
      (fderiv ℝ Ψ (f n z),fderiv ℝ (f n) z)∈TC×ˢDC := by
    filter_upwards [htLate,hdLate] with n hn hm z hz
    exact ⟨mem_image_of_mem _ (hn z hz),hm z hz⟩
  have hPair₀ (z : P) (hz : z∈S) :
      (fderiv ℝ Ψ (f₀ z),fderiv ℝ f₀ z)∈TC×ˢDC :=
    ⟨mem_image_of_mem _ (ht₀ z hz),hd₀ z hz⟩
  have hComp : Continuous (fun p : O×L=>p.1.comp p.2) := continuous_fst.clm_comp continuous_snd
  have hComposite : TendstoUniformlyOn (fun n z=>(fderiv ℝ Ψ (f n z)).comp (fderiv ℝ (f n) z))
      (fun z=>(fderiv ℝ Ψ (f₀ z)).comp (fderiv ℝ f₀ z)) atTop S :=
    UniformContinuousOn.comp_tendstoUniformlyOn_eventually hPairLate hPair₀
      ((hTC'.prod hDC).uniformContinuousOn_of_continuous hComp.continuousOn) hPair
  apply (hComposite.congr_right (fun z hz=>(hTrans.2.2 z (hIγ hz)).symm)).congr
  filter_upwards [B.same_rows_actual_observation_chain_on_inner hj] with n hn z hz
  exact (hn z (hsub (hBγ hz))).symm

#print axioms NativeBishopActualSmallSignedCRWindow.same_full_window_c1_and_observed_derivatives
end CannasHarness.Smooth.Ch11HoferNativeBubble
