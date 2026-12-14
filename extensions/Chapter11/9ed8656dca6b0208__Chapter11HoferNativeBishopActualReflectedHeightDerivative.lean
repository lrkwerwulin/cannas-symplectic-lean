import CannasHarness.Chapter11HoferNativeBishopActualRegularOriginSameNativeC1

/-! The same actual reflected prelimit rows are genuinely C¹,
so the original scalar height full first derivative is identified
at the actual seam without assuming a nonzero limit derivative.
Then the genuine chart chain rule sends those derivatives to the
same actual reflected limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19600000
set_option synthInstance.maxHeartbeats 1120000
noncomputable section
open Set Filter Function Manifold Metric Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IP" => 𝓘(ℝ,P)
local notation "IW" => 𝓘(ℝ,W)
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}
  {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

def originTargetHeight (B : NativeBishopActualRegularOriginWindow L U) : W→ℝ :=
  fun w=>(B.originChart w).1

theorem originTargetHeight_smooth (B : NativeBishopActualRegularOriginWindow L U) :
    ContDiffOn ℝ ∞ B.originTargetHeight B.originChart.source :=
  (contMDiff_fst.comp_contMDiffOn B.forward_smooth).contDiffOn

theorem actual_original_height_derivative_eq_reflected_chart_height
    (B : NativeBishopActualRegularOriginWindow L U) (hr : 0<r)
    (n : ℕ) (hN : B.ActualReflectedRow n) (z : P) (hz : z∈ball (0:P) B.R) (hzL : z.1≤0) :
    let f := nativeHoferEvenOddExtension (B.originCoordinates n)
    fderiv ℝ (fun w=>(L.trueOriginCayleyRows n w).1) z=
      (fderiv ℝ B.originTargetHeight (f z)).comp (fderiv ℝ f z) := by
  let Ω := ball (0:P) B.R
  let Lft := nativeHoferCRClosedLeft∩Ω
  let a := fun w=>(L.trueOriginCayleyRows n w).1
  let f := nativeHoferEvenOddExtension (B.originCoordinates n)
  let A₀ := B.originTargetHeight
  have hzC : z∈nativeBishopClosedCayleyLeft := hzL
  have hA : DifferentiableAt ℝ a z :=
    (L.trueOriginCayleyRows_smoothAt_of_closed_left hr n z hzC).fst.contDiffAt.differentiableAt (by simp)
  have hf : DifferentiableAt ℝ f z :=
    ((hN.smooth z hz).contDiffAt (isOpen_ball.mem_nhds hz)).differentiableAt one_ne_zero
  have hIm : f z∈B.originChart.source :=
    B.source_eq.symm ▸ ball_subset_ball B.δ_lt.le (hN.range hz)
  have hA₀ : DifferentiableAt ℝ A₀ (f z) :=
    ((B.originTargetHeight_smooth _ hIm).contDiffAt
      (B.originChart.open_source.mem_nhds hIm)).differentiableAt (by simp)
  have hC := hA₀.hasFDerivAt.comp z hf.hasFDerivAt
  have hZ : z∈Lft := ⟨hzL,hz⟩
  have hCS : HasFDerivWithinAt a ((fderiv ℝ A₀ (f z)).comp (fderiv ℝ f z)) Lft z :=
    hC.hasFDerivWithinAt.congr' (fun w (hw : w∈Lft)=>
      (congrArg Prod.fst (hN.literal ⟨hw.2,hw.1⟩)).symm) hZ
  exact ((native_hofer_CR_closed_left_uniqueDiffOn.inter isOpen_ball) z hZ).eq
    hA.hasFDerivAt.hasFDerivWithinAt hCS

theorem actual_same_reflected_subsequence_original_height_derivative_tendsto
    (B : NativeBishopActualRegularOriginWindow L U) (hr : 0<r)
    (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    {γ : ℝ} (hγ : γ≤B.R) {n₀ : ℕ} {ψ : ℕ→ℕ} {g : P→W} {Dg : P→P→L[ℝ]W}
    (hG : NativeHoferCRFixedWindowC1Limit (0:P) γ (closedBall (0:W) B.δ) B.speed.toNNReal
      (fun n=>nativeHoferEvenOddExtension (B.originCoordinates (n+n₀))) ψ g Dg)
    (z : P) (hz : z∈ball (0:P) γ) (hzL : z.1≤0) :
    Tendsto (fun n=>fderiv ℝ (fun w=>(L.trueOriginCayleyRows (ψ n+n₀) w).1) z)
      atTop (𝓝 (fderiv ℝ (B.originTargetHeight∘g) z)) := by
  let k := fun n=>ψ n+n₀
  let f := fun n=>nativeHoferEvenOddExtension (B.originCoordinates (k n))
  let A₀ := B.originTargetHeight
  have hK : StrictMono k := fun _ _ h=>Nat.add_lt_add_right (hG.strict_subsequence h) _
  have hLate := hK.tendsto_atTop.eventually (B.eventual_actual_true_origin_reflection hr hX hJ hJJ)
  have hzQ := ball_subset_ball hγ hz
  have hGz : g z∈B.originChart.source :=
    B.source_eq.symm ▸ closedBall_subset_ball B.δ_lt (hG.values_in_range (ball_subset_closedBall hz))
  have hV : Tendsto (fun n=>f n z) atTop (𝓝 (g z)) := hG.values_uniform.tendsto_at (ball_subset_closedBall hz)
  have hD : Tendsto (fun n=>fderiv ℝ (f n) z) atTop (𝓝 (fderiv ℝ g z)) := by
    rw [(hG.has_derivative z hz).fderiv]
    exact hG.derivatives_uniform.tendsto_at (ball_subset_closedBall hz)
  have hAc : ContinuousOn (fderiv ℝ A₀) B.originChart.source :=
    B.originTargetHeight_smooth.continuousOn_fderiv_of_isOpen B.originChart.open_source
      (by simp)
  have hA : Tendsto (fun n=>fderiv ℝ A₀ (f n z)) atTop (𝓝 (fderiv ℝ A₀ (g z))) :=
    ((hAc _ hGz).continuousAt (B.originChart.open_source.mem_nhds hGz)).tendsto.comp hV
  have hComp : Continuous (fun x : (W→L[ℝ]ℝ)×(P→L[ℝ]W)=>x.1.comp x.2) :=
    continuous_fst.clm_comp continuous_snd
  have hLim := (hComp.tendsto _).comp (hA.prodMk_nhds hD)
  have hD₀ : DifferentiableAt ℝ A₀ (g z) :=
    ((B.originTargetHeight_smooth _ hGz).contDiffAt
      (B.originChart.open_source.mem_nhds hGz)).differentiableAt (by simp)
  have he := (hD₀.hasFDerivAt.comp z (hG.has_derivative z hz).differentiableAt.hasFDerivAt).fderiv
  rw [he]
  apply hLim.congr'
  filter_upwards [hLate] with n hn
  exact (B.actual_original_height_derivative_eq_reflected_chart_height hr (k n) hn z hzQ hzL).symm

end NativeBishopActualRegularOriginWindow
#print axioms NativeBishopActualRegularOriginWindow.actual_original_height_derivative_eq_reflected_chart_height
#print axioms NativeBishopActualRegularOriginWindow.actual_same_reflected_subsequence_original_height_derivative_tendsto
end CannasHarness.Smooth.Ch11HoferNativeBubble
