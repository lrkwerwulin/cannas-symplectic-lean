import CannasHarness.Chapter11HoferNativeActualCayleyBoundaryWindowGreen

/-! Local pointwise Cayley jets alone do not justify whole-half-plane
dominated convergence. On fixed bounded pieces the actual uniform
density cap suffices. For the complement the genuine harmonic
window decays uniformly and one uses the true total-area budget. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1400000
noncomputable section
open Set Filter Function MeasureTheory Metric Topology
open scoped Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "U" => nativeHoferCROpenLeft
local notation "φ" => nativeHoferCayleyHarmonicWindow

private theorem native_hofer_left_positive_density_real_integrable_cap
    (f : P→ℝ) (hf : ContinuousOn f U) (hN : ∀ z∈U,0≤f z)
    {C : ℝ} (hC : 0≤C) (hL : (∫⁻ z in U,ENNReal.ofReal (f z) ∂volume)≤ENNReal.ofReal C) :
    IntegrableOn f U volume ∧ (∫ z in U,f z)≤C := by
  have hU := native_hofer_CR_open_left_isOpen.measurableSet
  have ha := hf.aestronglyMeasurable (μ:=(volume : Measure P)) hU
  have hn : 0≤ᵐ[(volume : Measure P).restrict U] f :=
    (ae_restrict_mem hU).mono hN
  exact ⟨⟨ha,(hasFiniteIntegral_iff_ofReal hn).mpr (hL.trans_lt ENNReal.ofReal_lt_top)⟩,by
    rw [integral_eq_lintegral_of_nonneg_ae hn ha,←ENNReal.toReal_ofReal hC]
    exact ENNReal.toReal_mono ENNReal.ofReal_ne_top hL⟩

private theorem native_hofer_left_harmonic_window_weight_integrable
    {R : ℝ} (hR : 0<R) {f : P→ℝ} (hf : ContinuousOn f U)
    (hN : ∀ z∈U,0≤f z) (hI : IntegrableOn f U volume) :
    IntegrableOn (fun z=>φ R z*f z) U volume := by
  have hU := native_hofer_CR_open_left_isOpen.measurableSet
  refine hI.mono' (((native_hofer_cayley_harmonic_window_continuousOn hR).mul hf).aestronglyMeasurable hU) ?_
  filter_upwards [ae_restrict_mem hU] with z hz
  obtain ⟨h₀,h₁⟩ := native_hofer_cayley_harmonic_window_bounds hR z (show z.1<0 from hz).le
  rw [Real.norm_of_nonneg (mul_nonneg h₀ (hN z hz))]
  exact (mul_le_mul_of_nonneg_right h₁ (hN z hz)).trans_eq (one_mul _)

theorem native_hofer_cayley_actual_weighted_mass_fixed_window_tendsto
    (d : ℕ→P→ℝ) (g : P→ℝ) (hd : ∀ n,ContinuousOn (d n) U) (hg : ContinuousOn g U)
    (hdN : ∀ n z,z∈U→0≤d n z) (hgN : ∀ z∈U,0≤g z)
    {B C : ℝ} (hC : 0≤C)
    (hCap : ∀ n z,z∈U→d n z≤B)
    (hMass : ∀ n,(∫⁻ z in U,ENNReal.ofReal (d n z) ∂volume)≤ENNReal.ofReal C)
    (hLimMass : (∫⁻ z in U,ENNReal.ofReal (g z) ∂volume)≤ENNReal.ofReal C)
    (hPoint : ∀ z∈U,Tendsto (fun n=>d n z) atTop (𝓝 (g z)))
    {R : ℝ} (hR : 0<R) :
    Tendsto (fun n=>∫ z in U,φ R z*d n z) atTop (𝓝 (∫ z in U,φ R z*g z)) := by
  have hU := native_hofer_CR_open_left_isOpen.measurableSet
  have hK := native_hofer_cayley_harmonic_window_continuousOn hR
  have hId := fun n=>native_hofer_left_positive_density_real_integrable_cap
    (d n) (hd n) (hdN n) hC (hMass n)
  obtain ⟨hIg,hMg⟩ := native_hofer_left_positive_density_real_integrable_cap g hg hgN hC hLimMass
  have hIφd := fun n=>native_hofer_left_harmonic_window_weight_integrable hR (hd n) (hdN n) (hId n).1
  have hIφg := native_hofer_left_harmonic_window_weight_integrable hR hg hgN hIg
  refine Metric.tendsto_nhds.mpr fun ε hε=>?_
  let S := 4*R*(C+1)/ε
  have hC₁ : 0<C+1 := by linarith
  have hS : 0<S := by dsimp [S]; positivity
  let B₀ := closedBall (0:P) S
  let W := U∩B₀
  let A := U \ B₀
  have hB₀ : MeasurableSet B₀ := isClosed_closedBall.measurableSet
  have hW : MeasurableSet W := hU.inter hB₀
  have hA : MeasurableSet A := hU.diff hB₀
  let μ := (volume : Measure P).restrict W
  have hWFin : (volume : Measure P) W<⊤ :=
    (measure_mono inter_subset_right).trans_lt (lt_top_iff_ne_top.mpr
      (show IsCompact B₀ from isCompact_closedBall (0:P) S).measure_ne_top)
  letI : IsFiniteMeasure μ := ⟨by
    change (volume : Measure P).restrict W univ<⊤
    rwa [Measure.restrict_apply_univ]⟩
  have hMeas (n : ℕ) : AEStronglyMeasurable (fun z=>φ R z*d n z) μ :=
    ((hK.mul (hd n)).mono inter_subset_left).aestronglyMeasurable hW
  have hBd (n : ℕ) : ∀ᵐ z ∂μ,‖φ R z*d n z‖≤B := by
    filter_upwards [ae_restrict_mem hW] with z hz
    obtain ⟨h₀,h₁⟩ := native_hofer_cayley_harmonic_window_bounds hR z (show z.1<0 from hz.1).le
    rw [Real.norm_of_nonneg (mul_nonneg h₀ (hdN n z hz.1))]
    exact ((mul_le_mul_of_nonneg_right h₁ (hdN n z hz.1)).trans_eq (one_mul _)).trans (hCap n z hz.1)
  have hConv : ∀ᵐ z ∂μ,Tendsto (fun n=>φ R z*d n z) atTop (𝓝 (φ R z*g z)) :=
    (ae_restrict_mem hW).mono (fun z hz=> (hPoint z hz.1).const_mul (φ R z))
  have hLocal := tendsto_integral_of_dominated_convergence (μ:=μ) (fun _=>B) hMeas
    (integrable_const B) hBd hConv
  have hSmall : R/S*C≤ε/4 := by
    calc
      _=(ε/4)*(C/(C+1)) := by dsimp [S]; field_simp [hR.ne',hε.ne',hC₁.ne']
      _≤(ε/4)*1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ hC₁).mpr (by linarith)) (by positivity)
      _=ε/4 := mul_one _
  have hTail (f : P→ℝ) (hfN : ∀ z∈U,0≤f z) (hf : IntegrableOn f U volume)
      (hfW : IntegrableOn (fun z=>φ R z*f z) U volume) (hMf : (∫ z in U,f z)≤C) :
      0≤(∫ z in A,φ R z*f z) ∧ (∫ z in A,φ R z*f z)≤ε/4 := by
    have hSub : A⊆U := sdiff_subset
    have hMem : ∀ᵐ z ∂((volume : Measure P).restrict A),z∈A := ae_restrict_mem hA
    have hN : ∀ᵐ z ∂((volume : Measure P).restrict U),0≤f z := (ae_restrict_mem hU).mono hfN
    have hA' : (∫ z in A,f z)≤∫ z in U,f z :=
      setIntegral_mono_set hf hN (Eventually.of_forall hSub)
    have hDom : ∀ᵐ z ∂((volume : Measure P).restrict A),φ R z*f z≤(R/S)*f z := by
      filter_upwards [hMem] with z hz
      have hOut : S≤‖z‖ :=
        (lt_of_not_ge (fun he=>hz.2 (mem_closedBall_zero_iff.mpr he))).le
      exact mul_le_mul_of_nonneg_right
        (native_hofer_cayley_harmonic_window_decay hR z (show z.1<0 from hz.1).le hS hOut)
        (hfN z hz.1)
    have hInt := integral_mono_ae (hfW.mono_set hSub) ((hf.mono_set hSub).const_mul (R/S)) hDom
    refine ⟨integral_nonneg_of_ae (hMem.mono fun z hz=>mul_nonneg
      (native_hofer_cayley_harmonic_window_bounds hR z (show z.1<0 from hz.1).le).1 (hfN z hz.1)),?_⟩
    rw [integral_const_mul] at hInt
    exact hInt.trans ((mul_le_mul_of_nonneg_left (hA'.trans hMf) (div_nonneg hR.le hS.le)).trans hSmall)
  filter_upwards [Metric.tendsto_nhds.mp hLocal (ε/4) (by positivity)] with n hn
  have hD := hTail (d n) (hdN n) (hId n).1 (hIφd n) (hId n).2
  have hG := hTail g hgN hIg hIφg hMg
  let x := ∫ z in W,φ R z*d n z
  let y := ∫ z in W,φ R z*g z
  let s := ∫ z in A,φ R z*d n z
  let t := ∫ z in A,φ R z*g z
  have h₁ : x+s=∫ z in U,φ R z*d n z := integral_inter_add_sdiff hB₀ (hIφd n)
  have h₂ : y+t=∫ z in U,φ R z*g z := integral_inter_add_sdiff hB₀ hIφg
  have hXY : |x-y|<ε/4 := by simpa only [Real.dist_eq] using hn
  change 0≤s ∧ s≤ε/4 at hD
  change 0≤t ∧ t≤ε/4 at hG
  have hST : |s-t|≤ε/4 := abs_le.mpr ⟨by linarith only [hD.1,hG.2],by linarith only [hD.2,hG.1]⟩
  rw [Real.dist_eq,←h₁,←h₂,show x+s-(y+t)=(x-y)+(s-t) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith)

theorem native_hofer_cayley_actual_weighted_mass_window_exhausts
    (g : P→ℝ) (hg : ContinuousOn g U) (hgN : ∀ z∈U,0≤g z)
    {C : ℝ} (hC : 0≤C) (hMass : (∫⁻ z in U,ENNReal.ofReal (g z) ∂volume)≤ENNReal.ofReal C) :
    Tendsto (fun R : ℝ=>∫ z in U,φ R z*g z) atTop (𝓝 (∫ z in U,g z)) := by
  let μ := (volume : Measure P).restrict U
  have hU := native_hofer_CR_open_left_isOpen.measurableSet
  have hI := (native_hofer_left_positive_density_real_integrable_cap g hg hgN hC hMass).1
  refine tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=atTop) g ?_ ?_ hI ?_
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    exact ((native_hofer_cayley_harmonic_window_continuousOn hR).mul hg).aestronglyMeasurable hU
  · filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    filter_upwards [ae_restrict_mem hU] with z hz
    obtain ⟨h₀,h₁⟩ := native_hofer_cayley_harmonic_window_bounds hR z (show z.1<0 from hz).le
    rw [Real.norm_of_nonneg (mul_nonneg h₀ (hgN z hz))]
    exact (mul_le_mul_of_nonneg_right h₁ (hgN z hz)).trans_eq (one_mul _)
  · refine (ae_restrict_mem hU).mono fun z hz=>?_
    simpa only [one_mul] using ((native_hofer_cayley_harmonic_window_tendsto_one z
      (show z.1<0 from hz).le).mul (tendsto_const_nhds (x:=g z)))

#print axioms native_hofer_cayley_actual_weighted_mass_fixed_window_tendsto
#print axioms native_hofer_cayley_actual_weighted_mass_window_exhausts
end CannasHarness.Smooth.Ch11HoferNativeBubble
