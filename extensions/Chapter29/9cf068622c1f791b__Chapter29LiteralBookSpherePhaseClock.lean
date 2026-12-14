import CannasHarness.Chapter29LiteralBookSpherePeriodRotation
import Mathlib.Analysis.SpecialFunctions.Complex.Log

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1400000
noncomputable section

open Set Function Topology Complex
open scoped ContDiff
namespace CannasHarness.Chapter29LiteralBookSpherePhaseClock
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation

/-- This is the same physical phase as the original residual real-clock action. -/
abbrev P (t : ℝ) : ℂ := (bookSpherePeriodPhase t).val

theorem phaseClock_apply (t : ℝ) :
    P t = Complex.exp ((t : ℂ) * bookSpherePeriodRate) := rfl

theorem phaseClock_add (t s : ℝ) : P (t+s) = P t * P s :=
  bookSpherePoleCharacter_add false t s

theorem phaseClock_ne_zero (t : ℝ) : P t ≠ 0 :=
  Complex.exp_ne_zero _

/-- True period lattice of the physical clock, not just an asserted period. -/
theorem phaseClock_eq_iff_int (t s : ℝ) :
    P t = P s ↔ ∃ n : ℤ, t = s + (n : ℝ) := by
  simp only [phaseClock_apply,Complex.exp_eq_exp_iff_exists_int]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n,?_⟩
    have hc : (t : ℂ) = (s : ℂ) + (n : ℂ) := by
      apply mul_right_cancel₀ (show bookSpherePeriodRate ≠ 0 from Complex.two_pi_I_ne_zero)
      rw [add_mul]
      exact hn
    exact_mod_cast hc
  · rintro ⟨n, rfl⟩
    exact ⟨n, by push_cast; rw [add_mul]; rfl⟩

theorem phaseClock_half : P (1/2) = -1 := by
  rw [phaseClock_apply,bookSpherePeriodRate]
  have h : (((1/2 : ℝ) : ℂ)) * (2 * (Real.pi : ℂ) * I) = (Real.pi : ℂ)*I := by
    push_cast
    ring
  rw [h,Complex.exp_pi_mul_I]

def phaseClockReadout (u : BookUnitPhase) : ℝ := u.val.arg / (2*Real.pi)

theorem phaseClockReadout_exact (u : BookUnitPhase) :
    P (phaseClockReadout u) = u.val := by
  have h := Complex.norm_mul_exp_arg_mul_I u.val
  rw [bookPhase_norm u,Complex.ofReal_one,one_mul] at h
  rw [phaseClock_apply]
  have he : (phaseClockReadout u : ℂ) * bookSpherePeriodRate = ((u.val.arg : ℝ) : ℂ)*I := by
    unfold phaseClockReadout bookSpherePeriodRate
    push_cast
    field_simp [Real.pi_ne_zero]
  rw [he]
  exact h

theorem phaseClock_surjective : Function.Surjective bookSpherePeriodPhase := by
  intro u
  exact ⟨phaseClockReadout u,Subtype.ext (phaseClockReadout_exact u)⟩

theorem phaseClockReadout_ge (u : BookUnitPhase) : -(1/2 : ℝ) < phaseClockReadout u := by
  apply (lt_div_iff₀ Real.two_pi_pos).mpr
  rw [show -(1/2 : ℝ) * (2*Real.pi) = -Real.pi by ring]
  exact Complex.neg_pi_lt_arg u.val

theorem phaseClockReadout_le (u : BookUnitPhase) : phaseClockReadout u ≤ (1/2 : ℝ) := by
  apply (div_le_iff₀ Real.two_pi_pos).mpr
  rw [show (1/2 : ℝ) * (2*Real.pi) = Real.pi by ring]
  exact Complex.arg_le_pi u.val

theorem phaseClockReadout_mem_open (u : BookUnitPhase) (hu : u.val ≠ -1) :
    phaseClockReadout u ∈ Ioo (-(1/2 : ℝ)) (1/2) := by
  refine ⟨phaseClockReadout_ge u,lt_of_le_of_ne (phaseClockReadout_le u) ?_⟩
  intro h
  apply hu
  rw [← phaseClockReadout_exact u,h,phaseClock_half]

theorem phaseClockReadout_inverse (t : ℝ) (ht : t ∈ Ioo (-(1/2 : ℝ)) (1/2)) :
    phaseClockReadout (bookSpherePeriodPhase t) = t := by
  have he := phaseClockReadout_exact (bookSpherePeriodPhase t)
  change P (phaseClockReadout (bookSpherePeriodPhase t)) = P t at he
  obtain ⟨n, hn⟩ := (phaseClock_eq_iff_int _ _).mp he
  have hv := phaseClockReadout_ge (bookSpherePeriodPhase t)
  have hw := phaseClockReadout_le (bookSpherePeriodPhase t)
  have hn1 : (-1 : ℝ) < (n : ℝ) := by linarith [ht.2]
  have hn2 : (n : ℝ) < 1 := by linarith [ht.1]
  have hni1 : (-1 : ℤ) < n := by exact_mod_cast hn1
  have hni2 : n < 1 := by exact_mod_cast hn2
  have h0 : n = 0 := by omega
  simpa [h0] using hn

theorem phaseClock_open_ne_cut (t : ℝ) (ht : t ∈ Ioo (-(1/2 : ℝ)) (1/2)) :
    P t ≠ -1 := by
  rw [← phaseClock_half]
  intro he
  obtain ⟨n, hn⟩ := (phaseClock_eq_iff_int _ _).mp he
  have h1 : (-1 : ℝ) < (n : ℝ) := by linarith [ht.1]
  have h2 : (n : ℝ) < 0 := by linarith [ht.2]
  have hn1 : (-1 : ℤ) < n := by exact_mod_cast h1
  have hn2 : n < 0 := by exact_mod_cast h2
  omega

theorem phaseClockReadout_continuousAt (u : BookUnitPhase) (hu : u.val ≠ -1) :
    ContinuousAt phaseClockReadout u := by
  have hs : u.val ∈ Complex.slitPlane := by
    apply Complex.mem_slitPlane_iff_arg.mpr
    refine ⟨?_,?_⟩
    · intro h
      have hp : phaseClockReadout u = (1/2 : ℝ) := by
        unfold phaseClockReadout
        rw [h]
        field_simp [Real.pi_ne_zero]
      exact ((phaseClockReadout_mem_open u hu).2.ne hp)
    · intro hz
      have h := bookPhase_norm u
      rw [hz,norm_zero] at h
      norm_num at h
  exact ((Complex.continuousAt_arg hs).comp continuous_subtype_val.continuousAt).div_const _

#print axioms phaseClock_eq_iff_int
#print axioms phaseClock_half
#print axioms phaseClockReadout_exact
#print axioms phaseClock_surjective
#print axioms phaseClockReadout_mem_open
#print axioms phaseClockReadout_inverse
#print axioms phaseClock_open_ne_cut
#print axioms phaseClockReadout_continuousAt
end CannasHarness.Chapter29LiteralBookSpherePhaseClock

