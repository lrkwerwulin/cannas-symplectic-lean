import CannasHarness.Chapter11HoferNativeReflectedCRTangentialWeakJetDifference

/-! Fundamental theorem on an actual segment, followed by the unit-mass
Jensen estimate and Fubini on genuine product Lebesgue measure. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 950000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
local notation "I" => Ioc (0:ℝ) 1

theorem native_hofer_CR_smooth_actual_segment_quotient
    (q : P→W) (hq : ContDiff ℝ 1 q) (e z : P) (h : ℝ) (hh : h≠0) :
    nativeHoferCRVectorDifference q e h z =
      ∫ t in I, fderiv ℝ q (z+t • (h • e)) e := by
  let γ : ℝ→P := fun t=>z+t • (h • e)
  let l : ℝ→W := fun t=>fderiv ℝ q (γ t) e
  have hγ : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
  have hl : Continuous l := ((hq.continuous_fderiv one_ne_zero).comp hγ).clm_apply continuous_const
  have hd (t : ℝ) : HasDerivAt (q∘γ) (h • l t) t := by
    have hg : HasDerivAt γ (h • e) t := by
      simpa [γ] using (((hasDerivAt_id t).smul_const (h • e)).const_add z)
    have ht := (hq.differentiable one_ne_zero (γ t)).hasFDerivAt.comp_hasDerivAt t hg
    simpa only [map_smul,l] using ht
  have hit : IntervalIntegrable (fun t=>h • l t) volume 0 1 :=
    (continuous_const.smul hl).intervalIntegrable _ _
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f:=q∘γ) (fun t _=>hd t) hit
  rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤1),integral_smul] at hFTC
  have he : h • (∫ t in I,l t)=q (z+h • e)-q z := by
    simpa [γ,Function.comp_def] using hFTC
  change h⁻¹ • (q (z+h • e)-q z)=∫ t in I,l t
  rw [←he,smul_smul,inv_mul_cancel₀ hh,one_smul]

private theorem native_hofer_CR_unit_interval_square_jensen (g : ℝ→W) (hg : Continuous g) :
    ‖∫ t in I,g t‖^2≤∫ t in I,‖g t‖^2 := by
  let σ := (volume : Measure ℝ).restrict I
  let a : ℝ→ℝ := fun t=>‖g t‖
  have ha : Continuous a := hg.norm
  have hσ : σ univ=1 := by
    rw [show σ univ=volume I by simp [σ],Real.volume_Ioc]
    norm_num
  have ia : Integrable a σ :=
    (ha.continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have ia2 : Integrable (fun x=>a x^2) σ :=
    ((ha.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have i1 : Integrable (fun _ : ℝ=>(1:ℝ)) σ := by
    haveI : IsFiniteMeasure σ := ⟨by rw [hσ]; simp⟩
    exact integrable_const 1
  have hb := native_hofer_CR_weighted_scalar_integral_square_le σ a (fun _=>1)
    (fun _=>zero_le_one) i1 (by simpa only [one_mul] using ia) (by simpa only [one_mul] using ia2)
  have hm : (∫ t, (1:ℝ) ∂σ)=1 := by simp [measureReal_def,hσ]
  rw [hm,one_mul] at hb
  simp only [one_mul] at hb
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_integral_le_integral_norm g) 2).trans hb

theorem native_hofer_CR_smooth_segment_Jensen_actual_L2
    (q : P→W) (hq : ContDiff ℝ 1 q) (e : P) (h : ℝ) (hh : h≠0)
    (p : P) (δ ε : ℝ) (hbuf : δ+‖h • e‖<ε) :
    (∫ z in ball p δ,‖nativeHoferCRVectorDifference q e h z‖^2 ∂ν)≤
      ∫ y in ball p ε,‖fderiv ℝ q y e‖^2 ∂ν := by
  let S := ball p δ
  let T := ball p ε
  let μ := Measure.restrict ν S
  let σ := (volume : Measure ℝ).restrict I
  let D : P→W := fun x=>fderiv ℝ q x e
  let G : P×ℝ→ℝ := fun y=>‖D (y.1+y.2 • (h • e))‖^2
  have hD : Continuous D := (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hG : Continuous G :=
    ((hD.comp (continuous_fst.add (continuous_snd.smul continuous_const))).norm).pow 2
  have hGint : Integrable G (μ.prod σ) := by
    change Integrable G ((Measure.restrict ν S).prod ((volume : Measure ℝ).restrict I))
    rw [Measure.prod_restrict]
    have hk := hG.continuousOn.integrableOn_compact (μ:=Measure.prod ν (volume : Measure ℝ)) ((isCompact_closedBall p δ).prod (isCompact_Icc (a:=(0:ℝ)) (b:=1)))
    exact hk.mono_set (prod_mono ball_subset_closedBall Ioc_subset_Icc_self)
  have hqint : MemLp (nativeHoferCRVectorDifference q e h) 2 μ :=
    native_hofer_CR_continuous_map_memLp_two_on_ball _
      (continuous_const.smul ((hq.continuous.comp (continuous_id.add continuous_const)).sub hq.continuous)) p δ
  have hDint : MemLp D 2 (Measure.restrict ν T) :=
    native_hofer_CR_continuous_map_memLp_two_on_ball _ hD p ε
  have hσ : σ univ=1 := by
    rw [show σ univ=volume I by simp [σ],Real.volume_Ioc]
    norm_num
  haveI : IsFiniteMeasure σ := ⟨by rw [hσ]; simp⟩
  let E := ∫ y in T,‖D y‖^2 ∂ν
  change (∫ z,‖nativeHoferCRVectorDifference q e h z‖^2 ∂μ)≤E
  calc
    _≤∫ z, (∫ t,G (z,t) ∂σ) ∂μ := by
      apply integral_mono (MemLp.integrable_norm_pow (p:=2) hqint (by decide)) hGint.integral_prod_left
      intro z
      change ‖nativeHoferCRVectorDifference q e h z‖^2≤∫ t,G (z,t) ∂σ
      rw [native_hofer_CR_smooth_actual_segment_quotient q hq e z h hh]
      exact native_hofer_CR_unit_interval_square_jensen _ (hD.comp (continuous_const.add
        (continuous_id.smul continuous_const)))
    _=∫ t, (∫ z,G (z,t) ∂μ) ∂σ :=
      (integral_prod G hGint).symm.trans (integral_prod_symm G hGint)
    _≤∫ _t, E ∂σ := by
      apply integral_mono_ae hGint.integral_prod_right (integrable_const E)
      filter_upwards [ae_restrict_mem (μ:=(volume : Measure ℝ)) (measurableSet_Ioc (a:=0) (b:=1))] with t ht
      have hta : ‖t • (h • e)‖≤‖h • e‖ := by
        rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1.le]
        exact mul_le_of_le_one_left (norm_nonneg _) ht.2
      have hB : δ+‖t • (h • e)‖<ε := by linarith
      have hs := (native_hofer_CR_fixed_inner_ball_shift_subset p _ ε δ hB).2
      exact (native_hofer_CR_shift_actual_memLp_two_and_square_bound _ hs D hDint).2
    _=E := by simp [measureReal_def,hσ]

#print axioms native_hofer_CR_smooth_actual_segment_quotient
#print axioms native_hofer_CR_smooth_segment_Jensen_actual_L2
end CannasHarness.Smooth.Ch11HoferNativeBoundary
