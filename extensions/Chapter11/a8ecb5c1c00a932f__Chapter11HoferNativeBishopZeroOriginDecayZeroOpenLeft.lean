import CannasHarness.Chapter11HoferNativeBishopSingularOriginalNormalDecay
import CannasHarness.Chapter11HoferNativeBishopNativeLeftAreaForcesOriginSlope
import CannasHarness.Chapter11HoferNativeBishopSameOriginalCayleyUnitDensityTendsto
import CannasHarness.Chapter11HoferNativeBishopSameNonzeroJetHeightBelowCeiling
import CannasHarness.Chapter11HoferNativeBishopObservedHeightGapWithoutSeamChart
import CannasHarness.Chapter11HoferNativeSelectedOriginalDensityCap

/-! Zero original origin slope in the limit forces the genuine
strict-left native horizontal density to vanish. A positive point
would produce actual original near-depth mass and violate the
signed Poisson estimate. On the true vertical axis, an actual
height deficit would also violate the exact tangent barrier. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 32500000
set_option synthInstance.maxHeartbeats 1600000
noncomputable section
open Set Filter Function Manifold Metric MeasureTheory Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferCharacteristicDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "left" => nativeHoferCROpenLeft
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]
  [TopologicalSpace M] [T2Space M] [CompactSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IV" => 𝓘(ℝ,V)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P} {F : NativeFixedCharacteristicBishopFamily α X J r ι K}
  {j : M→V} {A : ℝ}
  {S : NativeHoferUnweightedDiskSelection r
    (fun n=>nativeBubbleGradientSize (nativeBishopAffineObservedSpeed (E:=E) j)
      (F.projection n) (F.height n))}
  {σ : ℕ→ℕ}
namespace NativeBishopActualBoundedDepthCayleyC0

theorem actual_original_origin_normal_decay_forces_true_open_left_zero_horizontal
    (L : NativeBishopActualBoundedDepthCayleyC0 F j A S σ)
    (hr : 0<r) (hj : ContMDiff IE IV ∞ j) (hEmb : IsEmbedding j)
    (hInj : ∀ p,Injective (mfderiv IE IV j p))
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p w,Form.eval₁ α p w=0→Form.eval₁ α p (J p w)=0)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hJs : ∀ p,ContDiffOn ℝ ∞ (nativeHoferChartHorizontalAction α X J p) (extChartAt IE p).target)
    (hStrict : ∀ p w,Form.eval₁ α p w=0→w≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (hDecay : Tendsto (fun n=>fderiv ℝ (fun z=>(L.trueOriginCayleyRows n z).1) (0:P) domainS) atTop (𝓝 0)) :
    let k := fun n=>σ (L.τ n)
    let ρ := fun n=>S.scale (k n)
    let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (S.center (k n)))
    let H := nativeHalfHorizontalDensity α X (fun p v=>J p v) L.v
    let a := fun z=>(L.g z).1
    (∀ z∈left,H z=0) ∧ (∫⁻ z in left,ENNReal.ofReal (H z) ∂volume)=0 ∧
    (∀ t>0,let x : P := (-t,0)
      a x=A ∧ fderiv ℝ a x=0 ∧ mfderiv IP IE L.v x=0) ∧
    ∀ W : Set P,IsCompact W→W⊆left→
      Tendsto (fun n=>∫ y in T n '' W,nativeHoferBishopOriginalHorizontal F (k n+S.tail) y)
        atTop (𝓝 0) := by
  let k := fun n=>σ (L.τ n)
  let F' := F.reindex (fun n=>k n+S.tail)
  let ρ := fun n=>S.scale (k n)
  let b := fun n=>S.center (k n)
  let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  let H := nativeHalfHorizontalDensity α X (fun p v=>J p v) L.v
  let a := fun z=>(L.g z).1
  let hU := native_hofer_CR_open_left_isOpen
  let hPos := native_bishop_strict_actual_contact_positivity_nonnegative α J hStrict
  obtain ⟨hg,hu,hCR⟩ := L.actual_bounded_Cayley_same_original_strict_left_native_smooth_signed
    hr hj hEmb hInj hα hX hJ hJJ hJs
  have hv : ContMDiffOn IP IE ∞ L.v left := contMDiff_snd.comp_contMDiffOn hu
  have ha : ContDiffOn ℝ ∞ a left := contDiff_fst.comp_contDiffOn hg
  have hρ (n : ℕ) : 0<ρ n := S.scale_pos (k n)
  have hK : StrictMono k := fun _ _ h=>Nat.lt_of_add_lt_add_right (L.strict_actual h)
  have hScale : Tendsto ρ atTop (𝓝 0) := S.scale_zero.comp hK.tendsto_atTop
  have hLiteral (z : P) (hz : z∈left) : actualHoferDensity α L.v a unitHoferCutoff.toFun z=H z := by
    have ha' := ((ha z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
    have h := actual_hofer_density_identity α hα X hX (J (L.v z)) L.v hU hv a (fun _=>1) z hz ha'
      (differentiableAt_const (c:=(1:ℝ))) (hCR z hz)
    simpa [unitHoferCutoff,H,nativeHalfHorizontalDensity] using h
  have hH : ContinuousOn H left := by
    have hC : ContinuousOn (actualHoferDensity α L.v a unitHoferCutoff.toFun) left := by
      intro z hz
      exact (actual_hofer_density_continuousAt α hα L.v hU hv a unitHoferCutoff.toFun z hz
        ((ha z hz).contDiffAt (hU.mem_nhds hz)) unitHoferCutoff.smooth.contDiffAt).continuousWithinAt
    exact hC.congr (fun z hz=>(hLiteral z hz).symm)
  have hPoint (z : P) (hz : z∈left) :
      Tendsto (fun n=>nativeHoferBishopSameCayleyUnitDensity F' b ρ A n z) atTop (𝓝 (H z)) := by
    rw [←hLiteral z hz]
    exact L.actual_bounded_Cayley_same_original_unit_density_tendsto hr hj hEmb hInj hα hX hJ hJJ hJs z hz
  have hNonneg (z : P) (hz : z∈left) : 0≤H z := by
    refine ge_of_tendsto' (hPoint z hz) fun n=>?_
    let q := nativeCayleyRadialDir (b n)
    have hz' : z.1<0 := hz
    have hq : ‖q‖=1 := native_cayley_radial_dir_unit _
    have hIm : T n z∈nativeHoferRoundDisk r :=
      (native_cayley_cartesian_bijective_open hr (hρ n) q hq).mapsTo hz'
    have hRow : 0≤nativeHoferBishopOriginalHorizontal F' n (T n z) :=
      (actual_native_bishop_original_disk_horizontal_integrable_nonnegative F' hr hα hX hPos n).2 _ hIm
    rw [actual_native_bishop_Cayley_horizontal_density_jacobian F' hr hα hX b ρ hρ A n z hz']
    exact mul_nonneg (native_cayley_chart_actual_jacobian hr (hρ n) hq z hz'.le).2.le hRow
  obtain ⟨B,hB,hCap⟩ := actual_native_bishop_same_selected_original_horizontal_density_scale_cap
    F hα hX hJ hJs hj hInj S
  have hCap' (n : ℕ) (y : P) (hy : y∈nativeHoferRoundDisk r) :
      |nativeHoferBishopOriginalHorizontal F' n y|≤B/(ρ n)^2 :=
    hCap (k n) y (native_hofer_round_disk_subset_closed r hy)
  have hZero (z : P) (hz : z∈left) : H z=0 := by
    apply le_antisymm _ (hNonneg z hz)
    apply le_of_not_gt
    intro hP
    obtain ⟨η,hη,hEarly⟩ := actual_native_bishop_true_positive_open_left_horizontal_limit_forces_origin_slope
      F' hr hα hX hPos b ρ hρ hScale A hB hCap' H hH hPoint z hz hP
    have hS : ∀ᶠ n in atTop,η≤fderiv ℝ (fun w=>(L.trueOriginCayleyRows n w).1) (0:P) domainS :=
      hEarly.mono (fun _ hn=>hn.1)
    exact hη.not_ge (ge_of_tendsto hDecay hS)
  have hEnergy : (∫⁻ z in left,ENNReal.ofReal (H z) ∂volume)=0 := by
    rw [setLIntegral_congr_fun hU.measurableSet
      (show EqOn (fun z=>ENNReal.ofReal (H z)) (fun _=>0) left from fun z hz=>(congrArg ENNReal.ofReal (hZero z hz)).trans ENNReal.ofReal_zero),
      lintegral_zero]
  have hTop (z : P) (hz : z∈left) : a z≤A :=
    L.actual_bounded_Cayley_same_original_height_le_fixed_seam hr hα hX hStrict z (show z.1<0 from hz).le
  have hVert (t : ℝ) (ht : 0<t) :
      let x : P := (-t,0)
      a x=A ∧ fderiv ℝ a x=0 ∧ mfderiv IP IE L.v x=0 := by
    let x : P := (-t,0)
    have hx : x∈left := neg_neg_of_pos ht
    have he : a x=A := by
      apply le_antisymm (hTop x hx)
      apply le_of_not_gt
      intro hA
      obtain ⟨η,hη,hEarly⟩ := L.same_observed_height_gap_to_actual_seam_outward
        hr hα hX hJJ hPos x hx (sub_pos.mpr hA)
      have hS : ∀ᶠ n in atTop,η≤fderiv ℝ (fun w=>(L.trueOriginCayleyRows n w).1) (0:P) domainS :=
        hEarly.mono (fun _ hn=>hn.1)
      exact hη.not_ge (ge_of_tendsto hDecay hS)
    refine ⟨he,?_⟩
    by_contra hJ'
    have hh := native_bishop_true_CR_nonzero_jet_strict_height_below_actual_ceiling
      α hα X hX J L.v a hU hv ha hCR hStrict A x hx hTop hJ'
    rw [he,sub_self] at hh
    exact (lt_irrefl _) hh
  refine ⟨hZero,hEnergy,hVert,?_⟩
  intro W hW hL
  let M₀ := fun n=>∫⁻ z in W,ENNReal.ofReal (nativeHoferBishopSameCayleyUnitDensity F' b ρ A n z) ∂volume
  have hQM : Tendsto M₀ atTop (𝓝 (0:ℝ≥0∞)) := by
    have hL₁ := actual_native_bishop_Cayley_fixed_left_unit_mass_tends_by_original_density_cap
      F' hr hα hX b ρ hρ A hB hCap' hW hL H (fun z hz=>hPoint z (hL hz))
    rw [setLIntegral_congr_fun hW.isClosed.measurableSet
      (show EqOn (fun z=>ENNReal.ofReal (H z)) (fun _=>0) W from fun z hz=>(congrArg ENNReal.ofReal (hZero z (hL hz))).trans ENNReal.ofReal_zero),
      lintegral_zero] at hL₁
    exact hL₁
  have ht0 : Tendsto ENNReal.toReal (𝓝 (0:ℝ≥0∞)) (𝓝 (0:ℝ)) := by
    simpa only [ENNReal.toReal_zero] using ENNReal.tendsto_toReal (by simp : (0:ℝ≥0∞)≠⊤)
  apply (ht0.comp hQM).congr
  intro n
  have hh := actual_native_bishop_Cayley_horizontal_area_exact_image
    F' hr hα hX hPos b ρ hρ A n hW.isClosed.measurableSet hL
  have hI : MeasurableSet (T n '' W) := hh.1
  have hImg : T n '' W⊆nativeHoferRoundDisk r := by
    rintro _ ⟨z,hz,rfl⟩
    exact (native_cayley_cartesian_bijective_open hr (hρ n) _ (native_cayley_radial_dir_unit _)).mapsTo (hL hz)
  have hN : 0≤(∫ y in T n '' W,nativeHoferBishopOriginalHorizontal F' n y) :=
    integral_nonneg_of_ae ((ae_restrict_mem hI).mono (fun y hy=>
      (actual_native_bishop_original_disk_horizontal_integrable_nonnegative F' hr hα hX hPos n).2 y (hImg hy)))
  change (M₀ n).toReal=∫ y in T n '' W,nativeHoferBishopOriginalHorizontal F' n y
  exact (congrArg ENNReal.toReal hh.2.2).trans (ENNReal.toReal_ofReal hN)

end NativeBishopActualBoundedDepthCayleyC0

#print axioms NativeBishopActualBoundedDepthCayleyC0.actual_original_origin_normal_decay_forces_true_open_left_zero_horizontal
end CannasHarness.Smooth.Ch11HoferNativeBubble
