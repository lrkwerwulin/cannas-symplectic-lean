import CannasHarness.Chapter11ViterboActualCriticalActionDensity
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Positive critical action selects the open Hamiltonian energy
band, provided the exact pointwise action density is nonpositive
on its complement. This is a strict interval conclusion, not
merely a point of the periodic curve lying on a chosen side. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualPositiveEnergyBand
open Ch11ViterboActualCriticalActionDensity Ch11ViterboActualFenchelHamiltonianCorrespondence
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboActualContinuousHamiltonianCurve
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem viterbo_inner_with_orthogonal_complex_structure_self_zero
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (v : E) : inner ℝ v (J v)=0 := by
  let j : E→ₗᵢ[ℝ]E := ⟨J.toLinearMap,hJi⟩
  have h := j.inner_map_map v (J v)
  change inner ℝ (J v) (J (J v))=inner ℝ v (J v) at h
  rw [hJ,inner_neg_right,real_inner_comm v (J v)] at h
  linarith only [h]

theorem actual_viterbo_every_native_hamiltonian_curve_constant_energy
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (T : ℝ) (x : ℝ→E)
    (hx : ActualViterboHamiltonianCurve (fun v=>J (p v)) T x) :
    ∀t∈Icc (0:ℝ) T,H (x t)=H (x 0) := by
  have hC : ContinuousOn (H∘x) (Icc (0:ℝ) T) :=
    (continuous_iff_continuousAt.mpr fun u=>(hH u).continuousAt).comp_continuousOn hx.1
  have hD (t : ℝ) (ht : t∈Ioo (0:ℝ) T) : HasDerivAt (H∘x) 0 t := by
    have h0 := viterbo_inner_with_orthogonal_complex_structure_self_zero J hJ hJi (p (x t))
    have hd : HasDerivAt (H∘x) (inner ℝ (p (x t)) (J (p (x t)))) t :=
      HasFDerivAt.comp_hasDerivAt_of_eq t (hH (x t)) (hx.2.2 t ht) rfl
    rwa [h0] at hd
  intro t ht
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hC.mono (Icc_subset_Icc le_rfl ht.2))
    (fun s hs=>hD s ⟨hs.1,hs.2.trans_le ht.2⟩) (intervalIntegrable_const (c:=(0:ℝ)))
  rw [intervalIntegral.integral_zero] at he
  exact sub_eq_zero.mp he.symm

variable [CompleteSpace E]

theorem actual_viterbo_positive_native_critical_selects_open_energy_band
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (a b : ℝ)
    (hBad : ∀x,H x≤a ∨ b≤H x→actualViterboCriticalActionDensity H p x≤0)
    (u : ActualViterboLpForcing E T)
    (hu : fderiv ℝ (actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)) u=0)
    (hPos : 0<actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H) u) :
    let x := actualViterboPeriodicInverse J (k:ℝ) T u
    H (x 0)∈Ioo a b ∧ ∀t∈Icc 0 T,H (x t)=H (x 0) := by
  let x := actualViterboPeriodicInverse J (k:ℝ) T u
  let μ := actualViterboPeriodMeasure T
  have hx := actual_viterbo_constructed_fenchel_critical_to_hamiltonian J hJ hJi hBk
    T hT.le hn H p hH hL u hu
  have hE := actual_viterbo_every_native_hamiltonian_curve_constant_energy J hJ hJi H p hH T x hx
  refine ⟨?_,hE⟩
  by_contra hz
  have hn' : H (x 0)≤a ∨ b≤H (x 0) := by
    simpa only [mem_Ioo,not_and_or,not_lt] using hz
  have hBad' : ∀ᵐ t ∂μ,actualViterboCriticalActionDensity H p (x t)≤0 := by
    filter_upwards [(ae_restrict_mem measurableSet_Ioc : ∀ᵐ t ∂μ,t∈Ioc (0:ℝ) T)] with t ht
    apply hBad
    rw [hE t (Ioc_subset_Icc_self ht)]
    exact hn'
  have hL0 : (∫ t,actualViterboCriticalActionDensity H p (x t) ∂μ)≤0 :=
    integral_nonpos_of_ae hBad'
  rw [actual_viterbo_native_critical_full_action_density J hJ hJi hBk T hT.le hn H p hH hL u hu] at hPos
  exact (not_lt_of_ge hL0) hPos

#print axioms actual_viterbo_every_native_hamiltonian_curve_constant_energy
#print axioms actual_viterbo_positive_native_critical_selects_open_energy_band
end CannasHarness.Smooth.Ch11ViterboActualPositiveEnergyBand

