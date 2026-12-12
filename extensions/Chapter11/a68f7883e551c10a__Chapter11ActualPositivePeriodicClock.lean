import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Algebra.Ring.Periodic

/-! The actual integral clock of a positive periodic coefficient
is a diffeomorphism of the whole line. The positive period of the
inverse-shift is exactly the integral over the original period. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped ContDiff

namespace CannasHarness.Smooth.Ch11ActualPositivePeriodicClock

def actualCharacteristicClock (a : ℝ→ℝ) (t : ℝ) : ℝ :=
  ∫ s in (0:ℝ)..t, a s

@[simp] theorem actual_characteristic_clock_zero (a : ℝ→ℝ) :
    actualCharacteristicClock a 0=0 := by simp [actualCharacteristicClock]

theorem actual_characteristic_clock_hasDerivAt {a : ℝ→ℝ} (ha : Continuous a) (t : ℝ) :
    HasDerivAt (actualCharacteristicClock a) (a t) t :=
  intervalIntegral.integral_hasDerivAt_right (ha.intervalIntegrable 0 t)
    ha.stronglyMeasurable.stronglyMeasurableAtFilter ha.continuousAt

theorem actual_characteristic_clock_shift {a : ℝ→ℝ} (ha : Continuous a)
    {T : ℝ} (hT : Periodic a T) (t : ℝ) :
    actualCharacteristicClock a (t+T)=actualCharacteristicClock a t+actualCharacteristicClock a T := by
  let P := actualCharacteristicClock a
  have hD (x : ℝ) : HasDerivAt (fun y=>P (y+T)-P y) 0 x := by
    have h := ((actual_characteristic_clock_hasDerivAt ha (x+T)).comp x
      ((hasDerivAt_id x).add_const T)).sub (actual_characteristic_clock_hasDerivAt ha x)
    change HasDerivAt (fun y=>P (y+T)-P y) (a (x+T)*1-a x) x at h
    simpa only [mul_one,hT x,sub_self] using h
  have h := is_const_of_deriv_eq_zero (fun x=>(hD x).differentiableAt)
    (fun x=>(hD x).deriv) t 0
  change P (t+T)-P t=P (0+T)-P 0 at h
  rw [zero_add,show P 0=0 from actual_characteristic_clock_zero a,sub_zero] at h
  exact sub_eq_iff_eq_add'.mp h

theorem actual_characteristic_clock_strictMono {a : ℝ→ℝ} (ha : Continuous a)
    (hp : ∀ t,0<a t) : StrictMono (actualCharacteristicClock a) :=
  strictMono_of_deriv_pos (fun t=>by rw [(actual_characteristic_clock_hasDerivAt ha t).deriv]; exact hp t)

theorem actual_characteristic_clock_int_periods {a : ℝ→ℝ} (ha : Continuous a)
    {T : ℝ} (hT : 0<T) (hper : Periodic a T) (n : ℤ) :
    actualCharacteristicClock a ((n:ℝ)*T)=(n:ℝ)*actualCharacteristicClock a T := by
  let P := actualCharacteristicClock a
  let A := P T
  let g : ℝ→ℝ := fun t=>P t-(A/T)*t
  have hmul : (A/T)*T=A := div_mul_cancel₀ A (ne_of_gt hT)
  have hPer : Periodic g T := by
    intro t
    change P (t+T)-(A/T)*(t+T)=P t-(A/T)*t
    have hs : P (t+T)=P t+A := actual_characteristic_clock_shift ha hper t
    rw [hs,mul_add,hmul]
    dsimp [A]
    ring
  have hg := hPer.int_mul_eq n
  change P ((n:ℝ)*T)-(A/T)*((n:ℝ)*T)=P 0-(A/T)*0 at hg
  rw [show P 0=0 from actual_characteristic_clock_zero a,mul_zero,sub_zero] at hg
  have hh : (A/T)*((n:ℝ)*T)=(n:ℝ)*A := by
    rw [mul_left_comm,hmul]
  exact (sub_eq_zero.mp hg).trans hh

theorem actual_characteristic_clock_surjective {a : ℝ→ℝ} (ha : Continuous a)
    (hp : ∀ t,0<a t) {T : ℝ} (hT : 0<T) (hper : Periodic a T) :
    Surjective (actualCharacteristicClock a) := by
  let P := actualCharacteristicClock a
  let A := P T
  have hA : 0<A := by
    have h := actual_characteristic_clock_strictMono ha hp hT
    simpa [A,P] using h
  have hc : Continuous P := continuous_iff_continuousAt.mpr
    (fun t=>(actual_characteristic_clock_hasDerivAt ha t).continuousAt)
  intro y
  obtain ⟨N,hN⟩ := exists_nat_gt (|y|/A)
  have hgt : |y|<(N:ℝ)*A := (div_lt_iff₀ hA).mp hN
  have hh : 0≤(N:ℝ)*T := mul_nonneg (Nat.cast_nonneg N) hT.le
  have hInt₀ : P (-((N:ℝ)*T))=-((N:ℝ)*A) := by
    simpa [P,A] using actual_characteristic_clock_int_periods ha hT hper (-(N:ℤ))
  have hInt₁ : P ((N:ℝ)*T)=(N:ℝ)*A := by
    simpa [P,A] using actual_characteristic_clock_int_periods ha hT hper (N:ℤ)
  have hy : y∈Icc (P (-((N:ℝ)*T))) (P ((N:ℝ)*T)) := by
    rw [hInt₀,hInt₁]
    exact ⟨by linarith [neg_abs_le y], (le_abs_self y).trans hgt.le⟩
  obtain ⟨x,_,h⟩ := intermediate_value_Icc (show -((N:ℝ)*T)≤(N:ℝ)*T by linarith)
    hc.continuousOn hy
  exact ⟨x,h⟩

theorem actual_characteristic_clock_smooth {a : ℝ→ℝ} (ha : ContDiff ℝ ∞ a) :
    ContDiff ℝ ∞ (actualCharacteristicClock a) := by
  rw [contDiff_infty_iff_deriv]
  have h (t : ℝ) := actual_characteristic_clock_hasDerivAt ha.continuous t
  exact ⟨fun t=>(h t).differentiableAt,(funext fun t=>(h t).deriv).symm ▸ ha⟩

/-- Exact whole-line clock and its positive period displacement.
No supplied inverse or rescaling of an assumed endpoint is used. -/
theorem exists_actual_periodic_characteristic_clock {a : ℝ→ℝ} (ha : ContDiff ℝ ∞ a)
    (hp : ∀ t,0<a t) {T : ℝ} (hT : 0<T) (hPer : Periodic a T) :
    ∃ W : ℝ≃ₜℝ, (W : ℝ→ℝ)=actualCharacteristicClock a ∧
      ContDiff ℝ ∞ W ∧ ContDiff ℝ ∞ W.symm ∧
      0<actualCharacteristicClock a T ∧
      (∀ s : ℝ,W.symm (s+actualCharacteristicClock a T)=W.symm s+T) ∧
      ∀ s : ℝ,HasDerivAt W.symm (a (W.symm s))⁻¹ s := by
  let P := actualCharacteristicClock a
  let W : ℝ≃ₜℝ :=
    (StrictMono.orderIsoOfSurjective P (actual_characteristic_clock_strictMono ha.continuous hp)
      (actual_characteristic_clock_surjective ha.continuous hp hT hPer)).toHomeomorph
  have hWP : (W : ℝ→ℝ)=P := rfl
  have hDs (s : ℝ) : HasDerivAt W (a s) s := hWP.symm ▸
    actual_characteristic_clock_hasDerivAt ha.continuous s
  have hWs : ContDiff ℝ ∞ W := hWP.symm ▸ actual_characteristic_clock_smooth ha
  have hW' : ContDiff ℝ ∞ W.symm :=
    W.contDiff_symm_deriv (fun t=>(hp t).ne') hDs hWs
  have hPt : 0<P T := by
    have h := actual_characteristic_clock_strictMono ha.continuous hp hT
    simpa [P] using h
  have hPww (s : ℝ) : P (W.symm s)=s := by rw [←hWP,W.apply_symm_apply]
  refine ⟨W,hWP,hWs,hW',hPt,?_,?_⟩
  · intro s
    apply W.injective
    rw [W.apply_symm_apply]
    change s+P T=P (W.symm s+T)
    have hs : P (W.symm s+T)=P (W.symm s)+P T :=
      actual_characteristic_clock_shift ha.continuous hPer (W.symm s)
    rw [hs,hPww]
  · intro s
    exact HasDerivAt.of_local_left_inverse W.symm.continuous.continuousAt
      (hDs (W.symm s)) (hp _).ne' (Eventually.of_forall W.apply_symm_apply)

#print axioms actual_characteristic_clock_shift
#print axioms actual_characteristic_clock_surjective
#print axioms exists_actual_periodic_characteristic_clock
end CannasHarness.Smooth.Ch11ActualPositivePeriodicClock

