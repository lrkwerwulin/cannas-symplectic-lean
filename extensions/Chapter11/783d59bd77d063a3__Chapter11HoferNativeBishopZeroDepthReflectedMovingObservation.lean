import CannasHarness.Chapter11HoferNativeBishopZeroDepthOriginalObservedPoint
import CannasHarness.Chapter11HoferNativeBishopActualRegularOriginSameNativeC1

/-! Transfer the actual observed derivative of the same moving
strictly-left centers to the true seam using the real regular chart.
The observed derivative across the seam is that of the reflected
extension, not of the independently clamped C0 limit on its right. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Manifold Bundle Metric Topology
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
local notation "IV" => 𝓘(ℝ,V)
local notation "IC" => ModelWithCorners.prod 𝓘(ℝ,ℝ) IE
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ} {L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ} {U : Set P}
namespace NativeBishopActualRegularOriginWindow

def originFullActualObservation (B : NativeBishopActualRegularOriginWindow L U) (z : W) : ℝ×V :=
  ((B.originChart z).1,j (B.originChart z).2)

theorem originFullActualObservation_smooth (B : NativeBishopActualRegularOriginWindow L U)
    (hj : ContMDiff IE IV ∞ j) :
    ContDiffOn ℝ ∞ B.originFullActualObservation B.originChart.source := by
  have hF : ContMDiffOn IW IC ∞ B.originChart B.originChart.source := B.forward_smooth
  exact (contMDiff_fst.comp_contMDiffOn hF).contDiffOn.prodMk
    (hj.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hF)).contDiffOn

theorem actual_zero_depth_reflected_seam_observer_from_original_moving_center
    (B : NativeBishopActualRegularOriginWindow L U)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hd : L.d=0) {γ : ℝ} (hγ : 0<γ) (hγB : γ≤B.R)
    {n₀ : ℕ} {ψ : ℕ→ℕ} {g : P→W} {Dg : P→P→L[ℝ]W}
    (hG : NativeHoferCRFixedWindowC1Limit (0:P) γ (closedBall (0:W) B.δ) B.speed.toNNReal
      (fun n=>nativeHoferEvenOddExtension (B.originCoordinates (n+n₀))) ψ g Dg) :
    let k := fun n=>ψ n+n₀
    let z := fun n=>L.actualMovingOriginalCayleyPoint (k n)
    let w := B.originFullActualObservation∘g
    (∀ᶠ n in atTop,z n∈ball (0:P) γ∩nativeHoferCROpenLeft) ∧
    ContDiffOn ℝ 1 w (ball (0:P) γ) ∧
    Tendsto (fun n=>fderiv ℝ (L.actualMovingOriginalCayleyObservation (k n)) (z n))
      atTop (𝓝 (fderiv ℝ w (0:P))) ∧
    (1/16:ℝ)≤‖fderiv ℝ w (0:P)‖ := by
  let k := fun n=>ψ n+n₀
  let Z := fun n=>L.actualMovingOriginalCayleyPoint (k n)
  let f := fun n=>nativeHoferEvenOddExtension (B.originCoordinates (k n))
  let Q := B.originChart
  let Ψ := B.originFullActualObservation
  let Ω := ball (0:P) γ
  let Γ := closedBall (0:P) γ
  let w := Ψ∘g
  have hK : StrictMono k := fun _ _ h=>Nat.add_lt_add_right (hG.strict_subsequence h) _
  have hD₀ := L.actual_zero_depth_moving_original_center_converges_to_seam_and_height hd
  have hZ : Tendsto Z atTop (𝓝 (0:P)) := hD₀.1.comp hK.tendsto_atTop
  have hz₀ : (0:P)∈Ω := mem_ball_self hγ
  have hzΓ : (0:P)∈Γ := ball_subset_closedBall hz₀
  have hMem : ∀ᶠ n in atTop,Z n∈Ω∩nativeHoferCROpenLeft :=
    (hZ.eventually (isOpen_ball.mem_nhds hz₀)).mono fun n hn=>
      ⟨hn,(L.actual_unscaled_moving_center_observation_jet_lower hr hj (k n)).1⟩
  have hWithin : Tendsto Z atTop (𝓝[Γ] (0:P)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hZ,hMem.mono fun _ hn=>ball_subset_closedBall hn.1⟩
  have hV : Tendsto (fun n=>f n (Z n)) atTop (𝓝 (g 0)) :=
    hG.values_uniform.tendsto_comp (hG.values_continuous 0 hzΓ) hWithin
  have hD : Tendsto (fun n=>fderiv ℝ (f n) (Z n)) atTop (𝓝 (Dg 0)) :=
    hG.derivatives_uniform.tendsto_comp (hG.derivatives_continuous 0 hzΓ) hWithin
  have hOne : ContDiffOn ℝ 1 Ψ Q.source :=
    (B.originFullActualObservation_smooth hj).of_le (by simp)
  have hMaps : MapsTo g Ω Q.source := fun z hz=>
    B.source_eq.symm ▸ closedBall_subset_ball B.δ_lt (hG.values_in_range (ball_subset_closedBall hz))
  have hG₀ : g 0∈Q.source := hMaps hz₀
  have hC : ContDiffOn ℝ 1 w Ω := hOne.comp hG.c1 hMaps
  have hCont : ContinuousAt (fderiv ℝ Ψ) (g 0) :=
    ((hOne.continuousOn_fderiv_of_isOpen Q.open_source (by rfl)) _ hG₀).continuousAt
      (Q.open_source.mem_nhds hG₀)
  have hΨD : Tendsto (fun n=>fderiv ℝ Ψ (f n (Z n))) atTop (𝓝 (fderiv ℝ Ψ (g 0))) :=
    hCont.tendsto.comp hV
  have hComp : Continuous (fun y : (W→L[ℝ](ℝ×V))×(P→L[ℝ]W)=>y.1.comp y.2) :=
    continuous_fst.clm_comp continuous_snd
  have hDψ : DifferentiableAt ℝ Ψ (g 0) :=
    ((hOne _ hG₀).contDiffAt (Q.open_source.mem_nhds hG₀)).differentiableAt one_ne_zero
  have hAt : HasFDerivAt w ((fderiv ℝ Ψ (g 0)).comp (Dg 0)) 0 :=
    hDψ.hasFDerivAt.comp 0 (hG.has_derivative 0 hz₀)
  have hT : Tendsto (fun n=>fderiv ℝ (L.actualMovingOriginalCayleyObservation (k n)) (Z n))
      atTop (𝓝 (fderiv ℝ w (0:P))) := by
    rw [hAt.fderiv]
    refine ((hComp.tendsto _).comp (hΨD.prodMk_nhds hD)).congr' ?_
    have hRows := hK.tendsto_atTop.eventually (B.eventual_actual_true_origin_reflection hr hX hJ hJJ)
    filter_upwards [hMem,hRows] with n hn hnR
    have hzR : Z n∈ball (0:P) B.R := ball_subset_ball hγB hn.1
    have hzL : Z n∈nativeHoferCROpenLeft := hn.2
    have hRange : f n (Z n)∈Q.source := B.source_eq.symm ▸ ball_subset_ball B.δ_lt.le (hnR.range hzR)
    have hDiff : DifferentiableAt ℝ (f n) (Z n) :=
      ((hnR.smooth _ hzR).contDiffAt (isOpen_ball.mem_nhds hzR)).differentiableAt one_ne_zero
    have hΨn : DifferentiableAt ℝ Ψ (f n (Z n)) :=
      ((hOne _ hRange).contDiffAt (Q.open_source.mem_nhds hRange)).differentiableAt one_ne_zero
    have hGerm : L.actualMovingOriginalCayleyObservation (k n)=ᶠ[𝓝 (Z n)] Ψ∘f n := by
      filter_upwards [(isOpen_ball.inter native_hofer_CR_open_left_isOpen).mem_nhds ⟨hzR,hzL⟩] with z hz
      have hEq := hnR.literal ⟨hz.1,(show z.1<0 from hz.2).le⟩
      exact (congrArg (fun y : ℝ×M=>(y.1,j y.2)) hEq).symm
    exact ((hΨn.hasFDerivAt.comp (Z n) hDiff.hasFDerivAt).congr_of_eventuallyEq hGerm).fderiv.symm
  have hLo : (1/16:ℝ)≤‖fderiv ℝ w (0:P)‖ :=
    isClosed_Ici.mem_of_tendsto (continuous_norm.continuousAt.tendsto.comp hT)
      (Eventually.of_forall fun n=>(L.actual_unscaled_moving_center_observation_jet_lower hr hj (k n)).2)
  exact ⟨hMem,hC,hT,hLo⟩

end NativeBishopActualRegularOriginWindow

#print axioms NativeBishopActualRegularOriginWindow.originFullActualObservation_smooth
#print axioms NativeBishopActualRegularOriginWindow.actual_zero_depth_reflected_seam_observer_from_original_moving_center
end CannasHarness.Smooth.Ch11HoferNativeBubble
