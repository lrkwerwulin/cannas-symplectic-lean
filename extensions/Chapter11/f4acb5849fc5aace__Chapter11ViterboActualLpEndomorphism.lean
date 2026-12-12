import CannasHarness.Chapter11ViterboActualPeriodicLpCompact
import Mathlib.Topology.Order.ProjIcc

/-! Canonical evaluation of actual continuous traces as native periodic L²
classes, and the genuine resulting compact L² endomorphism. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualPeriodicLpCompact Ch11ViterboActualPeriodicLpBounded
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualSmoothPeriodicInverse

local instance (T : ℝ) : CompactSpace ↥(Icc (0:ℝ) T) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualViterboTraceExtend (T : ℝ) (hT : 0≤T) (c : C(↥(Icc (0:ℝ) T),E)) (t : ℝ) : E :=
  c (projIcc 0 T hT t)

omit [NormedSpace ℝ E] in
theorem actual_viterbo_trace_extend_memLp (T : ℝ) (hT : 0≤T) (c : C(↥(Icc (0:ℝ) T),E)) :
    MemLp (actualViterboTraceExtend T hT c) 2 (actualViterboPeriodMeasure T) :=
  MemLp.of_bound (c.continuous.comp continuous_projIcc).aestronglyMeasurable ‖c‖
    (Eventually.of_forall fun t=>ContinuousMap.norm_coe_le_norm (f := c) (projIcc 0 T hT t))

def actualViterboTraceToLpLinear (T : ℝ) (hT : 0≤T) :
    C(↥(Icc (0:ℝ) T),E)→ₗ[ℝ]ActualViterboLpForcing E T where
  toFun c := (actual_viterbo_trace_extend_memLp T hT c).toLp (actualViterboTraceExtend T hT c)
  map_add' c d := (actual_viterbo_trace_extend_memLp T hT c).toLp_add
    (actual_viterbo_trace_extend_memLp T hT d)
  map_smul' r c := (actual_viterbo_trace_extend_memLp T hT c).toLp_const_smul r

theorem actual_viterbo_trace_Lp_norm_le (T : ℝ) (hT : 0≤T) (c : C(↥(Icc (0:ℝ) T),E)) :
    ‖actualViterboTraceToLpLinear T hT c‖≤Real.sqrt T*‖c‖ := by
  let μ := actualViterboPeriodMeasure T
  have hμ : μ univ=ENNReal.ofReal T := by simp [μ,actualViterboPeriodMeasure,Real.volume_Ioc]
  have hconst : MemLp (fun _ : ℝ=>‖c‖) (2:ℝ≥0∞) μ := memLp_const _
  have hmono : eLpNorm (actualViterboTraceExtend T hT c) (2:ℝ≥0∞) μ≤
      eLpNorm (fun _ : ℝ=>‖c‖) (2:ℝ≥0∞) μ :=
    eLpNorm_mono_ae (Eventually.of_forall fun t=>
      (ContinuousMap.norm_coe_le_norm (f := c) (projIcc 0 T hT t)).trans_eq
        (Real.norm_of_nonneg (norm_nonneg c)).symm)
  change ‖(actual_viterbo_trace_extend_memLp T hT c).toLp (actualViterboTraceExtend T hT c)‖≤_
  rw [Lp.norm_toLp]
  refine (ENNReal.toReal_mono hconst.eLpNorm_ne_top hmono).trans_eq ?_
  rw [eLpNorm_const' _ (by norm_num) (by simp),hμ,ENNReal.toReal_mul,
    ←ENNReal.toReal_rpow,ENNReal.toReal_ofReal hT,ENNReal.toReal_ofNat,←Real.sqrt_eq_rpow,
    toReal_enorm,Real.norm_of_nonneg (norm_nonneg c),mul_comm]

def actualViterboTraceToLp (T : ℝ) (hT : 0≤T) :
    C(↥(Icc (0:ℝ) T),E)→L[ℝ]ActualViterboLpForcing E T :=
  (actualViterboTraceToLpLinear T hT).mkContinuous (Real.sqrt T)
    (actual_viterbo_trace_Lp_norm_le T hT)

theorem actual_viterbo_trace_toLp_ae (T : ℝ) (hT : 0≤T) (c : C(↥(Icc (0:ℝ) T),E)) :
    (actualViterboTraceToLp T hT c : ℝ→E) =ᵐ[actualViterboPeriodMeasure T]
      actualViterboTraceExtend T hT c :=
  (actual_viterbo_trace_extend_memLp T hT c).coeFn_toLp

def actualViterboLpEndomorphism (J : E→L[ℝ]E) (k T : ℝ) (hT : 0≤T) :
    ActualViterboLpForcing E T →L[ℝ] ActualViterboLpForcing E T :=
  (actualViterboTraceToLp T hT).comp (actualViterboLpBoundedContinuousInverse J k T hT)

theorem actual_viterbo_Lp_endomorphism_formula_ae (J : E→L[ℝ]E) (k T : ℝ) (hT : 0≤T)
    (f : ActualViterboLpForcing E T) :
    (actualViterboLpEndomorphism J k T hT f : ℝ→E) =ᵐ[actualViterboPeriodMeasure T]
      actualViterboPeriodicInverse J k T f := by
  exact (actual_viterbo_trace_toLp_ae T hT _).trans (by
    change ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)),
      actualViterboTraceExtend T hT (actualViterboLpBoundedContinuousInverse J k T hT f) t=
        actualViterboPeriodicInverse J k T f t
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [actualViterboTraceExtend,projIcc_of_mem hT (Ioc_subset_Icc_self ht)]
    rfl)

theorem actual_viterbo_Lp_endomorphism_compact [FiniteDimensional ℝ E]
    (J : E→L[ℝ]E) (k T : ℝ) (hT : 0≤T) :
    IsCompactOperator (actualViterboLpEndomorphism J k T hT) :=
  (actual_viterbo_full_Lp_compact_operator J k T hT).clm_comp (actualViterboTraceToLp T hT)

#print axioms actual_viterbo_trace_Lp_norm_le
#print axioms actual_viterbo_Lp_endomorphism_formula_ae
#print axioms actual_viterbo_Lp_endomorphism_compact
end CannasHarness.Smooth.Ch11ViterboActualLpEndomorphism

