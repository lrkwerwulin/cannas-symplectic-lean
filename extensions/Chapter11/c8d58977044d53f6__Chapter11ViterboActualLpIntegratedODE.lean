import CannasHarness.Chapter11ViterboActualIntegrableProductRule
import CannasHarness.Chapter11ViterboActualPeriodicLpBounded

/-! True integrated dynamics for the actual continuous representative of an
arbitrary native L² forcing class, with an explicit L² derivative density. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualLpIntegratedODE
open Ch11ViterboSmoothLinearRotation Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualPeriodicLpLinear
open Ch11ViterboActualPeriodicLpBounded Ch11ViterboActualPeriodicL1Bounds
open Ch11ViterboActualIntegrableProductRule

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualViterboIntegratedVelocity (J : E→L[ℝ]E) (k : ℝ) (f x : ℝ→E) (u : ℝ) : E :=
  J (f u)-k•J (x u)

theorem actual_viterbo_integrated_velocity_memLp (J : E→L[ℝ]E) (k T : ℝ)
    (f : ActualViterboLpForcing E T) (x : ℝ→E) (hx : ContinuousOn x (Icc 0 T)) :
    MemLp (actualViterboIntegratedVelocity J k f x) 2 (actualViterboPeriodMeasure T) := by
  obtain ⟨C,hC⟩ := isCompact_Icc.bddAbove_image hx.norm
  have hmeas : AEStronglyMeasurable x (actualViterboPeriodMeasure T) :=
    (hx.mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hxLp : MemLp x 2 (actualViterboPeriodMeasure T) := by
    refine MemLp.of_bound hmeas C ?_
    change ∀ᵐ t ∂(volume.restrict (Ioc (0:ℝ) T)),‖x t‖≤C
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hC (mem_image_of_mem _ (Ioc_subset_Icc_self ht))
  have hJx := hxLp.of_le_mul
    (J.continuous.comp_aestronglyMeasurable hmeas) (Eventually.of_forall fun t=>J.le_opNorm (x t))
  have hJf := (Lp.memLp f).of_le_mul
    (J.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f))
      (Eventually.of_forall fun t=>J.le_opNorm (f t))
  change MemLp ((fun t=>J (f t))-(k•(fun t=>J (x t)))) 2 (actualViterboPeriodMeasure T)
  exact hJf.sub (hJx.const_smul k)

theorem actual_viterbo_integrated_velocity_intervalIntegrable (J : E→L[ℝ]E) (k T : ℝ)
    (f : ActualViterboLpForcing E T) (x : ℝ→E) (hx : ContinuousOn x (Icc 0 T))
    {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    IntervalIntegrable (actualViterboIntegratedVelocity J k f x) volume s t := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
  have hLp := actual_viterbo_integrated_velocity_memLp J k T f x hx
  have hi : IntegrableOn (actualViterboIntegratedVelocity J k f x) (Ioc 0 T) volume :=
    hLp.integrable (by norm_num)
  exact hi.mono_set (Ioc_subset_Ioc hs ht)

variable [CompleteSpace E]

theorem actual_viterbo_Lp_integrated_ode (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v)
    (k T : ℝ) (f : ActualViterboLpForcing E T)
    {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    actualViterboPeriodicInverse J k T f t-actualViterboPeriodicInverse J k T f s=
      ∫ u in s..t,actualViterboIntegratedVelocity J k f (actualViterboPeriodicInverse J k T f) u := by
  let x := actualViterboPeriodicInverse J k T f
  let A := fun u=>actualViterboRotation J ((-k)*u)
  let D := fun u=>(-k)•J.comp (A u)
  let g := actualViterboIntegrand J k f
  let P := actualViterboPrimitive J k f
  let c := actualViterboMonodromyInverse J (k*T) (P T)+P s
  have hA : Continuous A := (actual_viterbo_rotation_smooth J (-k)).continuous
  have hD : Continuous D := continuous_const.smul (continuous_const.clm_comp hA)
  have hDer (u : ℝ) : HasDerivAt A (D u) u := actual_viterbo_rotation_derivative J hJ (-k) u
  have h0s := actual_viterbo_Lp_integrand_intervalIntegrable J k T f le_rfl hs (hst.trans ht)
  have hstG := actual_viterbo_Lp_integrand_intervalIntegrable J k T f hs hst ht
  have hrep (u : ℝ) (hu₀ : s≤u) (huT : u≤T) :
      x u=A u (c+∫ v in s..u,g v) := by
    have hsu := actual_viterbo_Lp_integrand_intervalIntegrable J k T f hs hu₀ huT
    have hP : P s+(∫ v in s..u,g v)=P u :=
      intervalIntegral.integral_add_adjacent_intervals h0s hsu
    change A u (actualViterboMonodromyInverse J (k*T) (P T)+P u)=_
    rw [←hP,←add_assoc]
  have hxS : x s=A s c := by
    rw [hrep s le_rfl (hst.trans ht),intervalIntegral.integral_same,add_zero]
  change x t-x s=_
  rw [hrep t hst ht,hxS,actual_viterbo_integrable_product_rule hst A D hA hD hDer g hstG c]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hst] at hu
  change (-k)•J (A u (c+∫ v in s..u,g v))+A u (g u)=actualViterboIntegratedVelocity J k f x u
  have huODE : A u (g u)=J (f u) := by
    change actualViterboRotation J ((-k)*u) (actualViterboRotation J (k*u) (J (f u)))=_
    rw [neg_mul]
    exact actual_viterbo_rotation_left_inverse J hJ _ _
  rw [←hrep u hu.1 (hu.2.trans ht),huODE]
  unfold actualViterboIntegratedVelocity
  module

#print axioms actual_viterbo_integrated_velocity_memLp
#print axioms actual_viterbo_integrated_velocity_intervalIntegrable
#print axioms actual_viterbo_Lp_integrated_ode
end CannasHarness.Smooth.Ch11ViterboActualLpIntegratedODE

