import CannasHarness.Chapter11ViterboActualPeriodicLpLinear
import CannasHarness.Chapter11ViterboActualPeriodicL1Bounds
import Mathlib.Topology.ContinuousMap.Compact

/-! The actual L² formula is bounded into true uniform norm, with an explicit
operator bound. Only the installed native Lp APIs and Hölder are needed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualPeriodicLpBounded
open Ch11ViterboSmoothLinearRotation Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualPeriodicLpLinear
open Ch11ViterboActualPeriodicL1Bounds

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem actual_viterbo_Lp_local_norm_integral (T : ℝ) (f : ActualViterboLpForcing E T)
    {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    (∫ u in s..t,‖f u‖) ≤ Real.sqrt (t-s)*‖f‖ := by
  let μ : Measure ℝ := volume.restrict (Ioc s t)
  letI : IsFiniteMeasure μ := ⟨by simp only [μ,Measure.restrict_apply_univ,
    Real.volume_Ioc,ENNReal.ofReal_lt_top]⟩
  have hm : μ≤actualViterboPeriodMeasure T :=
    Measure.restrict_mono (Ioc_subset_Ioc hs ht) le_rfl
  have hf : MemLp (f : ℝ→E) (2:ℝ≥0∞) μ := (Lp.memLp f).mono_measure hm
  have hfn : MemLp (fun u=>‖f u‖) (ENNReal.ofReal (2:ℝ)) μ := by simpa using hf.norm
  have hc : MemLp (fun _ : ℝ=>(1:ℝ)) (ENNReal.ofReal (2:ℝ)) μ := memLp_const _
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun u=>norm_nonneg (f u)) (Eventually.of_forall fun _=>zero_le_one) hfn hc
  simp only [mul_one,Real.rpow_two,one_pow] at hh
  rw [←Real.sqrt_eq_rpow,←Real.sqrt_eq_rpow] at hh
  have hconst : (∫ _ : ℝ,(1:ℝ) ∂μ)=t-s := by
    change (∫ _ in Ioc s t,(1:ℝ))=t-s
    rw [←intervalIntegral.integral_of_le hst]
    simp
  rw [hconst] at hh
  have help : eLpNorm (f : ℝ→E) (2:ℝ≥0∞) μ =
      ENNReal.ofReal (Real.sqrt (∫ u,‖f u‖^2 ∂μ)) := by
    rw [hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by simp)]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,Real.sqrt_eq_rpow,one_div]
  have hlocal : Real.sqrt (∫ u,‖f u‖^2 ∂μ)≤‖f‖ := by
    have hh' : ENNReal.ofReal (Real.sqrt (∫ u,‖f u‖^2 ∂μ))≤
        eLpNorm (f : ℝ→E) (2:ℝ≥0∞) (actualViterboPeriodMeasure T) :=
      help ▸ eLpNorm_mono_measure f hm
    rw [Lp.norm_def,←ENNReal.toReal_ofReal (Real.sqrt_nonneg _)]
    exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) hh'
  rw [intervalIntegral.integral_of_le hst]
  exact hh.trans ((mul_le_mul_of_nonneg_right hlocal (Real.sqrt_nonneg _)).trans_eq (mul_comm _ _))

theorem actual_viterbo_Lp_primitive_difference_bound (J : E→L[ℝ]E) (k T : ℝ)
    (f : ActualViterboLpForcing E T) {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    ‖actualViterboPrimitive J k f t-actualViterboPrimitive J k f s‖≤
      ((1+‖J‖)*‖J‖)*(Real.sqrt (t-s)*‖f‖) := by
  let g := actualViterboIntegrand J k f
  let A : ℝ := (1+‖J‖)*‖J‖
  have hA : 0≤A := by dsimp [A]; positivity
  have hG := actual_viterbo_Lp_integrand_intervalIntegrable J k T f le_rfl hs (hst.trans ht)
  have hG' := actual_viterbo_Lp_integrand_intervalIntegrable J k T f hs hst ht
  have hadd : (∫ u in (0:ℝ)..s,g u)+(∫ u in s..t,g u)=∫ u in (0:ℝ)..t,g u :=
    intervalIntegral.integral_add_adjacent_intervals hG hG'
  have heq : actualViterboPrimitive J k f t-actualViterboPrimitive J k f s=∫ u in s..t,g u := by
    unfold actualViterboPrimitive
    change (∫ u in (0:ℝ)..t,g u)-(∫ u in (0:ℝ)..s,g u)=_
    rw [←hadd]
    abel
  have hnorm : IntervalIntegrable (fun u=>A*‖f u‖) volume s t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
    have hf : IntegrableOn (fun u=>A*‖f u‖) (Ioc 0 T) volume :=
      (actual_viterbo_Lp_forcing_integrable T f).norm.const_mul A
    exact hf.mono_set (Ioc_subset_Ioc hs ht)
  have hi (u : ℝ) : ‖g u‖≤A*‖f u‖ := by
    calc
      ‖g u‖≤(1+‖J‖)*‖J (f u)‖ := actual_viterbo_rotation_norm_bound J _ _
      _≤(1+‖J‖)*(‖J‖*‖f u‖) :=
        mul_le_mul_of_nonneg_left (J.le_opNorm _) (by positivity)
      _=A*‖f u‖ := by unfold A; ring
  rw [heq]
  calc
    ‖∫ u in s..t,g u‖ ≤ ∫ u in s..t,‖g u‖ :=
      intervalIntegral.norm_integral_le_integral_norm hst
    _≤∫ u in s..t,A*‖f u‖ := intervalIntegral.integral_mono_on hst hG'.norm hnorm (fun u _=>hi u)
    _ = A*(∫ u in s..t,‖f u‖) := intervalIntegral.integral_const_mul _ _
    _≤_ := mul_le_mul_of_nonneg_left (actual_viterbo_Lp_local_norm_integral T f hs hst ht) hA

theorem actual_viterbo_Lp_formula_pointwise_bound (J : E→L[ℝ]E) (k T : ℝ)
    (f : ActualViterboLpForcing E T) {t : ℝ} (ht : t∈Icc (0:ℝ) T) :
    ‖actualViterboPeriodicInverse J k T f t‖ ≤
      (actualViterboL1BoundConst J k T*Real.sqrt T)*‖f‖ := by
  let L := actualViterboMonodromyInverse J (k*T)
  let p := actualViterboPrimitive J k f
  let C : ℝ := 1+‖J‖
  let A : ℝ := C*‖J‖
  let B : ℝ := Real.sqrt T*‖f‖
  have hT : 0≤T := ht.1.trans ht.2
  have hA : 0≤A := by dsimp [A,C]; positivity
  have hC : 0≤C := by dsimp [C]; positivity
  have hpT : ‖p T‖≤A*B := by
    simpa only [actual_viterbo_primitive_zero,sub_zero] using
      actual_viterbo_Lp_primitive_difference_bound J k T f le_rfl hT le_rfl
  have hpt : ‖p t‖≤A*B := by
    have h := actual_viterbo_Lp_primitive_difference_bound J k T f le_rfl ht.1 ht.2
    rw [actual_viterbo_primitive_zero,sub_zero,sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ht.2) (norm_nonneg _)) hA)
  change ‖actualViterboRotation J ((-k)*t) (L (p T)+p t)‖≤_
  calc
    ‖actualViterboRotation J ((-k)*t) (L (p T)+p t)‖≤C*‖L (p T)+p t‖ :=
      actual_viterbo_rotation_norm_bound J _ _
    _≤C*(‖L‖*(A*B)+A*B) := by
      refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ hpt)) hC
      exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hpT (norm_nonneg _))
    _=_ := by unfold actualViterboL1BoundConst A B C L; ring

local instance actualViterboLpIntervalCompact (T : ℝ) : CompactSpace ↥(Icc (0:ℝ) T) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

def actualViterboLpBoundedContinuousInverse (J : E→L[ℝ]E) (k T : ℝ) (hT : 0≤T) :
    ActualViterboLpForcing E T →L[ℝ] C(↥(Icc (0:ℝ) T),E) :=
  (actualViterboLpLinearIntoContinuous J k T hT).mkContinuous
    (actualViterboL1BoundConst J k T*Real.sqrt T) (fun f=>
      (ContinuousMap.norm_le _ (mul_nonneg
        (mul_nonneg (actual_viterbo_L1_const_nonneg J k T) (Real.sqrt_nonneg _))
        (norm_nonneg _))).mpr (fun t=>actual_viterbo_Lp_formula_pointwise_bound J k T f t.2))

@[simp] theorem actual_viterbo_Lp_bounded_eval (J : E→L[ℝ]E) (k T : ℝ) (hT : 0≤T)
    (f : ActualViterboLpForcing E T) (t : ↥(Icc (0:ℝ) T)) :
    actualViterboLpBoundedContinuousInverse J k T hT f t=actualViterboPeriodicInverse J k T f t := rfl

#print axioms actual_viterbo_Lp_local_norm_integral
#print axioms actual_viterbo_Lp_primitive_difference_bound
#print axioms actual_viterbo_Lp_formula_pointwise_bound
#print axioms actualViterboLpBoundedContinuousInverse
end CannasHarness.Smooth.Ch11ViterboActualPeriodicLpBounded

