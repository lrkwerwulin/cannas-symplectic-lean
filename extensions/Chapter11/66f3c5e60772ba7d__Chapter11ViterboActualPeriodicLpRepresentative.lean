import CannasHarness.Chapter11ViterboActualSmoothPeriodicInverse
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! An exact continuous cyclic representative for genuinely square-integrable
forcing classes, defined using the same variation-of-constants formula.
This file does not yet assert a weak derivative or surjectivity of a Sobolev operator. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualPeriodicLpRepresentative
open Ch11ViterboSmoothLinearRotation Ch11ViterboActualSmoothPeriodicInverse

def actualViterboPeriodMeasure (T : ℝ) : Measure ℝ := volume.restrict (Ioc 0 T)

instance actualViterboPeriodMeasureFinite (T : ℝ) :
    IsFiniteMeasure (actualViterboPeriodMeasure T) := by
  refine ⟨?_⟩
  simp [actualViterboPeriodMeasure,Real.volume_Ioc]

abbrev ActualViterboLpForcing (E : Type*) [NormedAddCommGroup E] (T : ℝ) :=
  Lp E (2:ℝ≥0∞) (actualViterboPeriodMeasure T)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem actual_viterbo_Lp_forcing_integrable (T : ℝ) (f : ActualViterboLpForcing E T) :
    Integrable (f : ℝ→E) (actualViterboPeriodMeasure T) :=
  (Lp.memLp f).integrable (by norm_num)

omit [NormedSpace ℝ E] in
theorem actual_viterbo_Lp_forcing_square_integrable (T : ℝ) (f : ActualViterboLpForcing E T) :
    Integrable (fun t=>‖f t‖^2) (actualViterboPeriodMeasure T) :=
  (Lp.memLp f).integrable_norm_pow (by norm_num : (2:ℕ)≠0)

theorem actual_viterbo_integrand_measurable {μ : Measure ℝ} (J : E→L[ℝ]E)
    (k : ℝ) (f : ℝ→E) (hf : AEStronglyMeasurable f μ) :
    AEStronglyMeasurable (actualViterboIntegrand J k f) μ := by
  have hJf : AEStronglyMeasurable (fun t=>J (f t)) μ := J.continuous.comp_aestronglyMeasurable hf
  have hJJf : AEStronglyMeasurable (fun t=>J (J (f t))) μ :=
    J.continuous.comp_aestronglyMeasurable hJf
  have hc : Continuous (fun t:ℝ=>Real.cos (k*t)) :=
    Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hs : Continuous (fun t:ℝ=>Real.sin (k*t)) :=
    Real.continuous_sin.comp (continuous_const.mul continuous_id)
  have heq : actualViterboIntegrand J k f =
      (fun t=>Real.cos (k*t)•J (f t))+(fun t=>Real.sin (k*t)•J (J (f t))) := by
    funext t
    rw [actualViterboIntegrand,actual_viterbo_rotation_eval]
    rfl
  rw [heq]
  exact (hc.aestronglyMeasurable.smul hJf).add (hs.aestronglyMeasurable.smul hJJf)

theorem actual_viterbo_integrand_integrable {μ : Measure ℝ} (J : E→L[ℝ]E)
    (k : ℝ) (f : ℝ→E) (hf : Integrable f μ) :
    Integrable (actualViterboIntegrand J k f) μ := by
  refine (hf.norm.const_mul ((1+‖J‖)*‖J‖)).mono'
    (actual_viterbo_integrand_measurable J k f hf.aestronglyMeasurable) ?_
  filter_upwards with t
  rw [actualViterboIntegrand,actual_viterbo_rotation_eval]
  have hc : ‖Real.cos (k*t)‖≤1 := by rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hs : ‖Real.sin (k*t)‖≤1 := by rw [Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  calc
    ‖Real.cos (k*t)•J (f t)+Real.sin (k*t)•J (J (f t))‖ ≤
        ‖Real.cos (k*t)•J (f t)‖+‖Real.sin (k*t)•J (J (f t))‖ := norm_add_le _ _
    _≤‖J (f t)‖+‖J (J (f t))‖ := by
      rw [norm_smul,norm_smul]
      exact add_le_add (by simpa using mul_le_mul_of_nonneg_right hc (norm_nonneg (J (f t))))
        (by simpa using mul_le_mul_of_nonneg_right hs (norm_nonneg (J (J (f t)))))
    _≤(1+‖J‖)*‖J (f t)‖ := by
      rw [add_mul,one_mul]
      exact add_le_add_right (J.le_opNorm _) _
    _≤((1+‖J‖)*‖J‖)*‖f t‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (J.le_opNorm _) (by positivity)

theorem actual_viterbo_period_primitive_ae_independent (J : E→L[ℝ]E)
    (k T : ℝ) {f g : ℝ→E} (hfg : f =ᵐ[actualViterboPeriodMeasure T] g)
    {t : ℝ} (ht : t∈Icc (0:ℝ) T) :
    actualViterboPrimitive J k f t=actualViterboPrimitive J k g t := by
  apply intervalIntegral.integral_congr_ae_restrict
  have hloc : f =ᵐ[volume.restrict (uIoc (0:ℝ) t)] g := by
    rw [uIoc_of_le ht.1]
    exact ae_mono (Measure.restrict_mono (Ioc_subset_Ioc le_rfl ht.2) le_rfl) hfg
  filter_upwards [hloc] with x hx
  simp only [actualViterboIntegrand,hx]

theorem actual_viterbo_period_formula_ae_independent (J : E→L[ℝ]E)
    (k T : ℝ) (hT : 0≤T) {f g : ℝ→E} (hfg : f =ᵐ[actualViterboPeriodMeasure T] g)
    {t : ℝ} (ht : t∈Icc (0:ℝ) T) :
    actualViterboPeriodicInverse J k T f t=actualViterboPeriodicInverse J k T g t := by
  simp only [actualViterboPeriodicInverse,
    actual_viterbo_period_primitive_ae_independent J k T hfg ht,
    actual_viterbo_period_primitive_ae_independent J k T hfg (right_mem_Icc.mpr hT)]

theorem actual_viterbo_Lp_primitive_continuousOn (J : E→L[ℝ]E) (k T : ℝ)
    (hT : 0≤T) (f : ActualViterboLpForcing E T) :
    ContinuousOn (actualViterboPrimitive J k f) (Icc 0 T) := by
  have hG : IntervalIntegrable (actualViterboIntegrand J k f) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      (actual_viterbo_integrand_integrable J k f (actual_viterbo_Lp_forcing_integrable T f))
  unfold actualViterboPrimitive
  rw [←uIcc_of_le hT]
  exact intervalIntegral.continuousOn_primitive_interval' hG (left_mem_uIcc : (0:ℝ)∈uIcc 0 T)

theorem actual_viterbo_Lp_formula_continuousOn (J : E→L[ℝ]E) (k T : ℝ)
    (hT : 0≤T) (f : ActualViterboLpForcing E T) :
    ContinuousOn (actualViterboPeriodicInverse J k T f) (Icc 0 T) := by
  unfold actualViterboPeriodicInverse
  exact ((actual_viterbo_rotation_smooth J (-k)).continuous.continuousOn).clm_apply
    (continuousOn_const.add (actual_viterbo_Lp_primitive_continuousOn J k T hT f))

theorem actual_viterbo_period_formula_endpoint (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hn : Real.cos (k*T)≠1 ∨ Real.sin (k*T)≠0)
    (f : ℝ→E) :
    actualViterboPeriodicInverse J k T f T=actualViterboPeriodicInverse J k T f 0 := by
  let p := actualViterboPrimitive J k f
  let x₀ := actualViterboMonodromyInverse J (k*T) (p T)
  have hr : actualViterboRotation J (k*T) x₀=x₀+p T := by
    have hm := actual_viterbo_monodromy_right_inverse J hJ hn (p T)
    change actualViterboMonodromy J (k*T) x₀=p T at hm
    rw [actual_viterbo_monodromy_eval] at hm
    have hp : actualViterboRotation J (k*T) x₀-x₀=p T := by
      rw [actual_viterbo_rotation_eval,←hm,sub_smul,one_smul]
      abel
    rw [←hp]
    abel
  calc
    actualViterboPeriodicInverse J k T f T =
        actualViterboRotation J (-(k*T)) (x₀+p T) := by
      simp only [actualViterboPeriodicInverse,neg_mul,x₀,p]
    _ = x₀ := by
      rw [←hr]
      exact actual_viterbo_rotation_left_inverse J hJ _ _
    _ = actualViterboPeriodicInverse J k T f 0 := by
      simp only [actualViterboPeriodicInverse,actual_viterbo_primitive_zero,mul_zero,add_zero,
        actual_viterbo_rotation_eval,Real.cos_zero,Real.sin_zero,one_smul,zero_smul]
      simp [x₀,p]

#print axioms actual_viterbo_Lp_forcing_square_integrable
#print axioms actual_viterbo_integrand_integrable
#print axioms actual_viterbo_period_formula_ae_independent
#print axioms actual_viterbo_Lp_formula_continuousOn
#print axioms actual_viterbo_period_formula_endpoint
end CannasHarness.Smooth.Ch11ViterboActualPeriodicLpRepresentative

