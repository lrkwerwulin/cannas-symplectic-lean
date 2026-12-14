import CannasHarness.Chapter11HoferNativeBishopCayleyOriginalHorizontalArea
import CannasHarness.Chapter11HoferNativeSeamReebTransverseHorizontal

/-! A true positive horizontal jet provides a fixed measurable
interior ball with uniform positive depth and mass. Fatou is used
only for the constant-one density and on that same measurable
ball, never on the whole energy supremum. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "IW" => 𝓘(ℝ,W)
local notation "rad" => nativeHoferEuclideanRadius

theorem native_hofer_actual_positive_left_patch_with_fixed_depth_and_euclidean_budgets
    {U : Set P} (hU : IsOpen U) (x z₀ : P) (hx : x∈U) (hLeft : x.1<0)
    (f : P→ℝ) (hf : ContinuousOn f U) (hp : 0<f x) :
    ∃ S : Set P,MeasurableSet S ∧ S⊆U ∧ 0<(∫⁻ z in S,ENNReal.ofReal (f z) ∂volume) ∧
      ∃ δ R₀ cap : ℝ,0<δ ∧ 0<R₀ ∧ 0<cap ∧
        (∀ z∈S,δ≤ -z.1) ∧ (∀ z∈S,rad z≤R₀) ∧ (∀ z∈S,rad (z-z₀)≤cap) := by
  let δ := (-x.1)/2
  let m := f x/2
  have hδ : 0<δ := by dsimp only [δ]; linarith only [hLeft]
  have hm : 0<m := half_pos hp
  have hU₁ : IsOpen {z : P|δ< -z.1} := isOpen_lt continuous_const continuous_fst.neg
  have hx₁ : x∈{z : P|δ< -z.1} := by
    change δ< -x.1
    dsimp only [δ]
    linarith only [hLeft]
  have hAt := (hf x hx).continuousAt (hU.mem_nhds hx)
  have hN : (U∩{z : P|δ< -z.1})∩f⁻¹' Ioi m∈𝓝 x :=
    inter_mem (inter_mem (hU.mem_nhds hx) (hU₁.mem_nhds hx₁))
      (hAt.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hp)))
  obtain ⟨e,he,hE⟩ := Metric.mem_nhds_iff.mp hN
  let d := e/2
  let S := ball x d
  let B := closedBall x d
  have hd : 0<d := half_pos he
  have hb : B⊆ball x e := closedBall_subset_ball (half_lt_self he)
  have hs : S⊆B := ball_subset_closedBall
  have hsE : S⊆(U∩{z : P|δ< -z.1})∩f⁻¹' Ioi m := hs.trans (hb.trans hE)
  have hvol : 0<(volume:Measure P) S := isOpen_ball.measure_pos _ ⟨x,mem_ball_self hd⟩
  have hL : (∫⁻ z in S,ENNReal.ofReal m ∂volume)≤∫⁻ z in S,ENNReal.ofReal (f z) ∂volume :=
    setLIntegral_mono' isOpen_ball.measurableSet
      (fun z hz=>ENNReal.ofReal_le_ofReal (show m<f z from (hsE hz).2).le)
  rw [setLIntegral_const] at hL
  have hF := (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hm).ne' hvol.ne').trans_le hL
  have hK : IsCompact B := isCompact_closedBall x d
  have hB : B.Nonempty := ⟨x,mem_closedBall_self hd.le⟩
  obtain ⟨y,_,hMax⟩ := hK.exists_isMaxOn hB native_hofer_euclidean_radius_continuous.continuousOn
  obtain ⟨v,_,hMax'⟩ := hK.exists_isMaxOn hB
    (native_hofer_euclidean_radius_continuous.comp (continuous_id.sub continuous_const)).continuousOn
  refine ⟨S,isOpen_ball.measurableSet,fun z hz=>(hsE hz).1.1,hF,δ,1+rad y,1+rad (v-z₀),hδ,
    add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _),
    add_pos_of_pos_of_nonneg zero_lt_one (norm_nonneg _),?_,?_,?_⟩
  · intro z hz
    exact (show δ< -z.1 from (hsE hz).1.2).le
  · intro z hz
    exact (hMax (hs hz)).trans (le_add_of_nonneg_left zero_le_one)
  · intro z hz
    exact (hMax' (hs hz)).trans (le_add_of_nonneg_left zero_le_one)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)

theorem actual_native_hofer_C1_fixed_horizontal_patch_liminf
    (α : Form E M 1) (hα : α.IsSmooth) (u₀ : W→M) (a₀ : W→ℝ)
    {T : Set W} (hT : IsOpen T) (hu₀ : ContMDiffOn IW IE ∞ u₀ T) (ha₀ : ContDiffOn ℝ ∞ a₀ T)
    (gₙ : ℕ→P→W) (g : P→W) {U S : Set P} (hU : IsOpen U) (hS : MeasurableSet S) (hSU : S⊆U)
    (hF : ∀ n,ContDiffOn ℝ 1 (gₙ n) U) (hIm : ∀ n,MapsTo (gₙ n) U T) (hG : MapsTo g U T)
    (hZ : ∀ z∈U,Tendsto (fun n=>gₙ n z) atTop (𝓝 (g z)))
    (hD : ∀ z∈U,Tendsto (fun n=>fderiv ℝ (gₙ n) z) atTop (𝓝 (fderiv ℝ g z))) :
    let f n := nativeHoferC1TargetPullbackDensity α u₀ a₀ (gₙ n) unitHoferCutoff
    let fLim := nativeHoferC1TargetPullbackDensity α u₀ a₀ g unitHoferCutoff
    (∫⁻ z in S,ENNReal.ofReal (fLim z) ∂volume)≤
      liminf (fun n=>∫⁻ z in S,ENNReal.ofReal (f n z) ∂volume) atTop := by
  let f n := nativeHoferC1TargetPullbackDensity α u₀ a₀ (gₙ n) unitHoferCutoff
  let fLim := nativeHoferC1TargetPullbackDensity α u₀ a₀ g unitHoferCutoff
  let μ := (volume:Measure P).restrict S
  let G n z := ENNReal.ofReal (f n z)
  have hm (n : ℕ) : AEMeasurable (G n) μ :=
    ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (((native_hofer_C1_cutoff_density_continuousOn α hα u₀ a₀ hT hu₀ ha₀ (gₙ n) hU
        (hF n) (hIm n) unitHoferCutoff).mono hSU).aestronglyMeasurable hS).aemeasurable
  have hConv : (fun z=>ENNReal.ofReal (fLim z))=ᵐ[μ] (fun z=>liminf (fun n=>G n z) atTop) :=
    (ae_restrict_iff' hS).mpr (Eventually.of_forall (fun z hz=>
      (ENNReal.tendsto_ofReal (native_hofer_C1_cutoff_density_converges_at_same_chart_jet
      α hα u₀ a₀ hT hu₀ ha₀ gₙ g z (hG (hSU hz)) (hZ z (hSU hz)) (hD z (hSU hz))
      unitHoferCutoff)).liminf_eq.symm))
  exact (lintegral_congr_ae hConv).trans_le (lintegral_liminf_le' hm)

#print axioms native_hofer_actual_positive_left_patch_with_fixed_depth_and_euclidean_budgets
#print axioms actual_native_hofer_C1_fixed_horizontal_patch_liminf
end CannasHarness.Smooth.Ch11HoferNativeBoundary
