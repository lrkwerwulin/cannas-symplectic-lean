import CannasHarness.Chapter30MarkedEndpointFTC
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Order.Hom.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Cannas §11.3 p.66: actual positive time accumulated along an
already given periodic trajectory. The clock is the previously
verified signed finite-mesh integral, not an assumed primitive. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000
noncomputable section
open Set Filter Function
open scoped Topology
namespace CannasHarness.Ch11ActualPositiveReebClock

open Cannas.ActualCoisotropicAffine

def actualPositiveTraceClock (c : ℝ → ℝ) (t : ℝ) : ℝ :=
  markedEndpointIntegral c 0 t

theorem actual_positive_trace_clock_zero (c : ℝ → ℝ) : actualPositiveTraceClock c 0 = 0 :=
  marked_endpoint_integral_self c 0

theorem actual_positive_trace_clock_has_derivative {c : ℝ → ℝ} (hc : Continuous c) (t : ℝ) :
    HasDerivAt (actualPositiveTraceClock c) (c t) t := by
  let a := min 0 t - 1
  let b := max 0 t + 1
  have ha : a < t := by dsimp [a]; linarith [min_le_right (0:ℝ) t]
  have hb : t < b := by dsimp [b]; linarith [le_max_right (0:ℝ) t]
  have h0 : (0:ℝ) ∈ Icc a b := by
    constructor
    · dsimp [a]; linarith [min_le_left (0:ℝ) t]
    · dsimp [b]; linarith [le_max_left (0:ℝ) t]
  exact (marked_endpoint_integral_hasDerivWithinAt (s := Icc a b)
    isCompact_Icc (convex_Icc a b) hc.continuousOn h0 ⟨ha.le,hb.le⟩).hasDerivAt
    (Icc_mem_nhds ha hb)

theorem actual_positive_trace_clock_is_strict_mono {c : ℝ → ℝ} (hc : Continuous c)
    (hpos : ∀ t, 0 < c t) : StrictMono (actualPositiveTraceClock c) := by
  apply strictMono_of_deriv_pos
  intro t
  rw [(actual_positive_trace_clock_has_derivative hc t).deriv]
  exact hpos t

theorem actual_positive_trace_clock_add_original_period {c : ℝ → ℝ} {P : ℝ}
    (hc : Continuous c) (hper : Periodic c P) (t : ℝ) :
    actualPositiveTraceClock c (t + P) =
      actualPositiveTraceClock c t + actualPositiveTraceClock c P := by
  let T := actualPositiveTraceClock c
  let Δ : ℝ → ℝ := fun u => T (u+P) - T u
  have hΔ (u : ℝ) : HasDerivAt Δ 0 u := by
    have hT := (actual_positive_trace_clock_has_derivative hc (u+P)).comp u
      ((hasDerivAt_id' u).add_const P)
    have hd := hT.sub (actual_positive_trace_clock_has_derivative hc u)
    have he : Δ = ((actualPositiveTraceClock c ∘ fun x : ℝ => x + P) -
        actualPositiveTraceClock c) := by
      funext x
      rfl
    rw [he]
    simpa only [mul_one,hper u,sub_self] using hd
  have hEq := is_const_of_deriv_eq_zero (fun u => (hΔ u).differentiableAt)
    (fun u => (hΔ u).deriv) t 0
  change T (t+P) - T t = T (0+P) - T 0 at hEq
  have h0 : T 0 = 0 := actual_positive_trace_clock_zero c
  rw [zero_add,h0,sub_zero] at hEq
  exact sub_eq_iff_eq_add'.mp hEq

theorem actual_positive_trace_clock_strictly_positive_period {c : ℝ → ℝ} {P : ℝ}
    (hc : Continuous c) (hpos : ∀ t, 0 < c t) (hP : 0 < P) :
    0 < actualPositiveTraceClock c P := by
  simpa only [actual_positive_trace_clock_zero] using
    (actual_positive_trace_clock_is_strict_mono hc hpos) hP

theorem actual_positive_trace_clock_surjective {c : ℝ → ℝ} {P : ℝ}
    (hc : Continuous c) (hper : Periodic c P) (hpos : ∀ t, 0 < c t) (hP : 0 < P) :
    Surjective (actualPositiveTraceClock c) := by
  let T := actualPositiveTraceClock c
  let A := T P
  have hA : 0 < A := actual_positive_trace_clock_strictly_positive_period hc hpos hP
  have hT0 : T 0 = 0 := actual_positive_trace_clock_zero c
  have hNat (n : ℕ) (u : ℝ) : T (u+(n:ℝ)*P) = T u + (n:ℝ)*A := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [Nat.cast_succ]
      have hS : u + ((n:ℝ)+1)*P = u+(n:ℝ)*P+P := by ring
      have hAdd : T (u+(n:ℝ)*P+P) = T (u+(n:ℝ)*P) + A :=
        actual_positive_trace_clock_add_original_period hc hper (u+(n:ℝ)*P)
      rw [hS,hAdd,ih]
      change T u + (n:ℝ)*A + A = T u + ((n:ℝ)+1)*A
      ring
  intro y
  obtain ⟨n,hn⟩ := exists_nat_gt (|y| / A)
  have hy : |y| < (n:ℝ)*A := (div_lt_iff₀ hA).mp hn
  let B := (n:ℝ)*P
  have hB : 0 ≤ B := mul_nonneg (Nat.cast_nonneg n) hP.le
  have hPlus : T B = (n:ℝ)*A := by simpa only [B,zero_add,hT0] using hNat n 0
  have hMinus : T (-B) = -((n:ℝ)*A) := by
    have hh := hNat n (-B)
    have hh' : (0:ℝ) = T (-B) + (n:ℝ)*A := by
      simpa only [B,neg_add_cancel,hT0] using hh
    linarith
  have hyI : y ∈ Icc (T (-B)) (T B) := by
    rw [hMinus,hPlus]
    exact ⟨by linarith [neg_abs_le y], by linarith [le_abs_self y]⟩
  have hC : Continuous T :=
    continuous_iff_continuousAt.2 (fun t => (actual_positive_trace_clock_has_derivative hc t).continuousAt)
  obtain ⟨t,_,ht⟩ := intermediate_value_Icc (show -B ≤ B by linarith)
    hC.continuousOn hyI
  exact ⟨t,ht⟩

/-- Both actual inverse identities are now available on all real times. -/
def actualPositiveTraceClockEquiv (c : ℝ → ℝ) (P : ℝ) (hc : Continuous c)
    (hper : Periodic c P) (hpos : ∀ t, 0 < c t) (hP : 0 < P) : ℝ ≃o ℝ :=
  StrictMono.orderIsoOfSurjective (actualPositiveTraceClock c)
    (actual_positive_trace_clock_is_strict_mono hc hpos)
    (actual_positive_trace_clock_surjective hc hper hpos hP)

theorem actual_positive_trace_clock_equiv_apply (c : ℝ → ℝ) (P : ℝ) (hc : Continuous c)
    (hper : Periodic c P) (hpos : ∀ t, 0 < c t) (hP : 0 < P) (t : ℝ) :
    actualPositiveTraceClockEquiv c P hc hper hpos hP t = actualPositiveTraceClock c t := rfl

theorem actual_positive_trace_clock_inverse_has_derivative
    (c : ℝ → ℝ) (P : ℝ) (hc : Continuous c) (hper : Periodic c P)
    (hpos : ∀ t, 0 < c t) (hP : 0 < P) (s : ℝ) :
    let T := actualPositiveTraceClockEquiv c P hc hper hpos hP
    HasDerivAt (fun u => T.symm u) (c (T.symm s))⁻¹ s := by
  let T := actualPositiveTraceClockEquiv c P hc hper hpos hP
  apply HasDerivAt.of_local_left_inverse
    (f := actualPositiveTraceClock c) T.symm.continuous.continuousAt
    (actual_positive_trace_clock_has_derivative hc (T.symm s)) (ne_of_gt (hpos _))
  exact Filter.Eventually.of_forall (fun u => T.apply_symm_apply u)

theorem actual_positive_trace_clock_inverse_sends_new_period_to_original
    (c : ℝ → ℝ) (P : ℝ) (hc : Continuous c) (hper : Periodic c P)
    (hpos : ∀ t, 0 < c t) (hP : 0 < P) (s : ℝ) :
    let T := actualPositiveTraceClockEquiv c P hc hper hpos hP
    T.symm (s + actualPositiveTraceClock c P) = T.symm s + P := by
  let T := actualPositiveTraceClockEquiv c P hc hper hpos hP
  apply T.injective
  rw [T.apply_symm_apply]
  change s + actualPositiveTraceClock c P = actualPositiveTraceClock c (T.symm s+P)
  rw [actual_positive_trace_clock_add_original_period hc hper]
  change s + actualPositiveTraceClock c P = T (T.symm s) + actualPositiveTraceClock c P
  rw [T.apply_symm_apply]

#print axioms actual_positive_trace_clock_has_derivative
#print axioms actual_positive_trace_clock_is_strict_mono
#print axioms actual_positive_trace_clock_add_original_period
#print axioms actual_positive_trace_clock_strictly_positive_period
#print axioms actual_positive_trace_clock_surjective
#print axioms actualPositiveTraceClockEquiv
#print axioms actual_positive_trace_clock_inverse_has_derivative
#print axioms actual_positive_trace_clock_inverse_sends_new_period_to_original
end CannasHarness.Ch11ActualPositiveReebClock
