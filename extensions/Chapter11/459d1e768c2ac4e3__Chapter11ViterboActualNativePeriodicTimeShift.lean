import CannasHarness.Chapter11ViterboActualPeriodicLpRepresentative
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-! Actual time rotation by the additive circle of length T on the
original native L² quotient over (0,T]. Representatives are only used
through genuine measure-preserving pullback, not chosen arbitrarily. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualNativePeriodicTimeShift
open Ch11ViterboActualPeriodicLpRepresentative

def actualViterboPeriodRotate (T : ℝ) (hT : 0<T) (a : AddCircle T) (t : ℝ) : ℝ :=
  letI : Fact (0<T) := ⟨hT⟩
  AddCircle.equivIoc T 0 (a+(t:AddCircle T))

theorem actual_viterbo_period_rotate_mem (T : ℝ) (hT : 0<T) (a : AddCircle T) (t : ℝ) :
    actualViterboPeriodRotate T hT a t∈Ioc 0 T := by
  letI : Fact (0<T) := ⟨hT⟩
  change (AddCircle.equivIoc T 0 (a+(t:AddCircle T)):ℝ)∈Ioc 0 T
  simpa only [zero_add] using (AddCircle.equivIoc T 0 (a+(t:AddCircle T))).property

theorem actual_viterbo_period_rotate_coe (T : ℝ) (hT : 0<T) (a : AddCircle T) (t : ℝ) :
    (actualViterboPeriodRotate T hT a t:AddCircle T)=a+(t:AddCircle T) := by
  letI : Fact (0<T) := ⟨hT⟩
  exact AddCircle.coe_equivIoc

theorem actual_viterbo_period_rotate_add (T : ℝ) (hT : 0<T) (a b : AddCircle T) (t : ℝ) :
    actualViterboPeriodRotate T hT a (actualViterboPeriodRotate T hT b t)=
      actualViterboPeriodRotate T hT (a+b) t := by
  letI : Fact (0<T) := ⟨hT⟩
  change (AddCircle.equivIoc T 0 (a+(actualViterboPeriodRotate T hT b t:AddCircle T)):ℝ)=
    (AddCircle.equivIoc T 0 ((a+b)+(t:AddCircle T)):ℝ)
  rw [actual_viterbo_period_rotate_coe,add_assoc]

theorem actual_viterbo_period_rotate_zero (T : ℝ) (hT : 0<T) {t : ℝ} (ht : t∈Ioc 0 T) :
    actualViterboPeriodRotate T hT 0 t=t := by
  letI : Fact (0<T) := ⟨hT⟩
  change (AddCircle.equivIoc T 0 (0+(t:AddCircle T)):ℝ)=t
  rw [zero_add (t:AddCircle T)]
  exact AddCircle.equivIoc_coe_of_mem (by simpa only [zero_add] using ht)

theorem actual_viterbo_period_rotate_measurePreserving (T : ℝ) (hT : 0<T) (a : AddCircle T) :
    MeasurePreserving (actualViterboPeriodRotate T hT a) (actualViterboPeriodMeasure T)
      (actualViterboPeriodMeasure T) := by
  letI : Fact (0<T) := ⟨hT⟩
  have h₁ := AddCircle.measurePreserving_mk T (0:ℝ)
  have h₂ := measurePreserving_add_left (volume : Measure (AddCircle T)) a
  have h₃ := AddCircle.measurePreserving_equivIoc T (a:=0)
  have h₄ := measurePreserving_subtype_coe (μa:=(volume : Measure ℝ))
      (measurableSet_Ioc (a:=(0:ℝ)) (b:=0+T))
  have h := h₄.comp (h₃.comp (h₂.comp h₁))
  unfold actualViterboPeriodRotate actualViterboPeriodMeasure
  simpa only [Function.comp_def,zero_add] using h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualViterboNativeTimeShift (T : ℝ) (hT : 0<T) (a : AddCircle T) :
    ActualViterboLpForcing E T→ₗᵢ[ℝ]ActualViterboLpForcing E T :=
  Lp.compMeasurePreservingₗᵢ ℝ _ (actual_viterbo_period_rotate_measurePreserving T hT a)

theorem actual_viterbo_native_time_shift_ae (T : ℝ) (hT : 0<T) (a : AddCircle T)
    (u : ActualViterboLpForcing E T) :
    (actualViterboNativeTimeShift T hT a u : ℝ→E)=ᵐ[actualViterboPeriodMeasure T]
      fun t=>u (actualViterboPeriodRotate T hT a t) :=
  Lp.coeFn_compMeasurePreserving u (actual_viterbo_period_rotate_measurePreserving T hT a)

theorem actual_viterbo_native_time_shift_zero (T : ℝ) (hT : 0<T)
    (u : ActualViterboLpForcing E T) : actualViterboNativeTimeShift T hT 0 u=u := by
  apply Lp.ext
  have h := actual_viterbo_native_time_shift_ae T hT 0 u
  filter_upwards [h,ae_restrict_mem (μ:=(volume : Measure ℝ))
    (measurableSet_Ioc (a:=(0:ℝ)) (b:=T))] with t ht hmem
  rwa [actual_viterbo_period_rotate_zero T hT hmem] at ht

theorem actual_viterbo_native_time_shift_add (T : ℝ) (hT : 0<T) (a b : AddCircle T)
    (u : ActualViterboLpForcing E T) :
    actualViterboNativeTimeShift T hT (a+b) u=
      actualViterboNativeTimeShift T hT a (actualViterboNativeTimeShift T hT b u) := by
  apply Lp.ext
  have ha := actual_viterbo_native_time_shift_ae T hT a (actualViterboNativeTimeShift T hT b u)
  have hb := (actual_viterbo_native_time_shift_ae T hT b u).comp_tendsto
    (actual_viterbo_period_rotate_measurePreserving T hT a).quasiMeasurePreserving.tendsto_ae
  have hab := actual_viterbo_native_time_shift_ae T hT (a+b) u
  filter_upwards [ha,hb,hab] with t hat hbt habt
  change actualViterboNativeTimeShift T hT b u (actualViterboPeriodRotate T hT a t)=
    u (actualViterboPeriodRotate T hT b (actualViterboPeriodRotate T hT a t)) at hbt
  rw [actual_viterbo_period_rotate_add,add_comm b a] at hbt
  exact habt.trans (hat.trans hbt).symm

def actualViterboNativeTimeShiftEquiv (T : ℝ) (hT : 0<T) (a : AddCircle T) :
    ActualViterboLpForcing E T≃ₗᵢ[ℝ]ActualViterboLpForcing E T :=
  LinearIsometryEquiv.ofSurjective (actualViterboNativeTimeShift T hT a) fun u=>by
    refine ⟨actualViterboNativeTimeShift T hT (-a) u,?_⟩
    rw [←actual_viterbo_native_time_shift_add,add_neg_cancel,actual_viterbo_native_time_shift_zero]

#print axioms actual_viterbo_period_rotate_measurePreserving
#print axioms actual_viterbo_native_time_shift_add
#print axioms actualViterboNativeTimeShiftEquiv
end CannasHarness.Smooth.Ch11ViterboActualNativePeriodicTimeShift
