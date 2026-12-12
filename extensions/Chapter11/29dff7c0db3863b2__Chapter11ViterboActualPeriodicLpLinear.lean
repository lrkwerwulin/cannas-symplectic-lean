import CannasHarness.Chapter11ViterboActualPeriodicLpRepresentative
import Mathlib.Topology.ContinuousMap.Algebra

/-! The actual L² forcing-class formula defines a real linear map into
continuous functions on the genuine period interval and identifies both endpoints. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualPeriodicLpLinear
open Ch11ViterboSmoothLinearRotation Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboActualPeriodicLpRepresentative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_viterbo_Lp_integrand_intervalIntegrable (J : E→L[ℝ]E) (k T : ℝ)
    (f : ActualViterboLpForcing E T) {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    IntervalIntegrable (actualViterboIntegrand J k f) volume s t := by
  apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mpr
  have hf : IntegrableOn (actualViterboIntegrand J k f) (Ioc 0 T) volume :=
    actual_viterbo_integrand_integrable J k f (actual_viterbo_Lp_forcing_integrable T f)
  exact hf.mono_set (Ioc_subset_Ioc hs ht)

theorem actual_viterbo_Lp_primitive_add (J : E→L[ℝ]E) (k T : ℝ)
    (f g : ActualViterboLpForcing E T) {t : ℝ} (ht : t∈Icc (0:ℝ) T) :
    actualViterboPrimitive J k (f+g : ActualViterboLpForcing E T) t=
      actualViterboPrimitive J k f t+actualViterboPrimitive J k g t := by
  refine (actual_viterbo_period_primitive_ae_independent J k T (Lp.coeFn_add f g) ht).trans ?_
  unfold actualViterboPrimitive
  calc
    (∫ u in (0:ℝ)..t,actualViterboIntegrand J k ((f:ℝ→E)+(g:ℝ→E)) u) =
      ∫ u in (0:ℝ)..t,actualViterboIntegrand J k f u+actualViterboIntegrand J k g u := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [actualViterboIntegrand,Pi.add_apply,map_add]
    _ = _ := intervalIntegral.integral_add
      (actual_viterbo_Lp_integrand_intervalIntegrable J k T f le_rfl ht.1 ht.2)
      (actual_viterbo_Lp_integrand_intervalIntegrable J k T g le_rfl ht.1 ht.2)

theorem actual_viterbo_Lp_primitive_smul (J : E→L[ℝ]E) (k T : ℝ)
    (r : ℝ) (f : ActualViterboLpForcing E T) {t : ℝ} (ht : t∈Icc (0:ℝ) T) :
    actualViterboPrimitive J k (r•f : ActualViterboLpForcing E T) t=
      r•actualViterboPrimitive J k f t := by
  refine (actual_viterbo_period_primitive_ae_independent J k T (Lp.coeFn_smul r f) ht).trans ?_
  unfold actualViterboPrimitive
  calc
    (∫ u in (0:ℝ)..t,actualViterboIntegrand J k (r•(f:ℝ→E)) u) =
      ∫ u in (0:ℝ)..t,r•actualViterboIntegrand J k f u := by
      apply intervalIntegral.integral_congr
      intro u _
      simp only [actualViterboIntegrand,Pi.smul_apply,map_smul]
    _ = _ := intervalIntegral.integral_smul r _

theorem actual_viterbo_Lp_formula_add (J : E→L[ℝ]E) (k T : ℝ)
    (f g : ActualViterboLpForcing E T) {t : ℝ} (ht : t∈Icc (0:ℝ) T) :
    actualViterboPeriodicInverse J k T (f+g : ActualViterboLpForcing E T) t=
      actualViterboPeriodicInverse J k T f t+actualViterboPeriodicInverse J k T g t := by
  have hT := right_mem_Icc.mpr (ht.1.trans ht.2)
  rw [actualViterboPeriodicInverse,actualViterboPeriodicInverse,actualViterboPeriodicInverse,
    actual_viterbo_Lp_primitive_add J k T f g ht, actual_viterbo_Lp_primitive_add J k T f g hT]
  simp only [map_add]
  abel

theorem actual_viterbo_Lp_formula_smul (J : E→L[ℝ]E) (k T : ℝ)
    (r : ℝ) (f : ActualViterboLpForcing E T) {t : ℝ} (ht : t∈Icc (0:ℝ) T) :
    actualViterboPeriodicInverse J k T (r•f : ActualViterboLpForcing E T) t=
      r•actualViterboPeriodicInverse J k T f t := by
  have hT := right_mem_Icc.mpr (ht.1.trans ht.2)
  rw [actualViterboPeriodicInverse,actualViterboPeriodicInverse,
    actual_viterbo_Lp_primitive_smul J k T r f ht, actual_viterbo_Lp_primitive_smul J k T r f hT,
    map_smul,←smul_add,map_smul]


def actualViterboLpLinearIntoContinuous (J : E→L[ℝ]E) (k T : ℝ) (hT : 0≤T) :
    ActualViterboLpForcing E T →ₗ[ℝ] C(↥(Icc (0:ℝ) T),E) where
  toFun f := ⟨fun t=>actualViterboPeriodicInverse J k T f t,
    continuousOn_iff_continuous_restrict.mp (actual_viterbo_Lp_formula_continuousOn J k T hT f)⟩
  map_add' f g := ContinuousMap.ext fun t=>actual_viterbo_Lp_formula_add J k T f g t.2
  map_smul' r f := ContinuousMap.ext fun t=>actual_viterbo_Lp_formula_smul J k T r f t.2

@[simp] theorem actual_viterbo_Lp_linear_eval (J : E→L[ℝ]E) (k T : ℝ) (hT : 0≤T)
    (f : ActualViterboLpForcing E T) (t : ↥(Icc (0:ℝ) T)) :
    actualViterboLpLinearIntoContinuous J k T hT f t=actualViterboPeriodicInverse J k T f t := rfl

theorem actual_viterbo_Lp_linear_cyclic_endpoints (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (k T : ℝ) (hT : 0≤T)
    (hNR : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠k*T) (f : ActualViterboLpForcing E T) :
    actualViterboLpLinearIntoContinuous J k T hT f ⟨T,right_mem_Icc.mpr hT⟩=
      actualViterboLpLinearIntoContinuous J k T hT f ⟨0,left_mem_Icc.mpr hT⟩ := by
  simp only [actual_viterbo_Lp_linear_eval]
  refine actual_viterbo_period_formula_endpoint J hJ k T (Or.inl ?_) f
  intro hc
  obtain ⟨n,hn⟩ := (Real.cos_eq_one_iff _).mp hc
  exact hNR n hn

#print axioms actual_viterbo_Lp_formula_add
#print axioms actual_viterbo_Lp_formula_smul
#print axioms actual_viterbo_Lp_linear_cyclic_endpoints
end CannasHarness.Smooth.Ch11ViterboActualPeriodicLpLinear

