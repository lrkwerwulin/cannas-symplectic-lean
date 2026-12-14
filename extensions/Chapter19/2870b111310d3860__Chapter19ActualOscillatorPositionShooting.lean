import CannasHarness.Chapter18ActualOscillatorFlow

/-! Concrete application of the printed §19.3–19.4 fixed-position
problem to the actual oscillator from §18.4. Only terminal position
is prescribed, not the entire final phase point. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Complex

namespace CannasHarness.Chapter19ActualOscillatorPositionShooting
open CannasHarness.Chapter18ActualOscillatorFlow

theorem actual_flow_qp_formula {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (T q p : ℝ) :
    flow m k T (q,p) =
      (q * Real.cos (frequency m k*T) + (p/springScale m k) * Real.sin (frequency m k*T),
       p * Real.cos (frequency m k*T) - springScale m k*q * Real.sin (frequency m k*T)) := by
  have hb := (springScale_pos hm hk).ne'
  rw [flow,decode_components,Complex.mul_re,Complex.mul_im,angularPhase_exact,
    Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_im]
  apply Prod.ext
  · change (springScale m k)⁻¹ *
        (Real.cos (frequency m k*T)*(springScale m k*q) - Real.sin (frequency m k*T)*(-p)) =
      q*Real.cos (frequency m k*T) + (p/springScale m k)*Real.sin (frequency m k*T)
    field_simp [hb]
    ring
  · change -(Real.cos (frequency m k*T)*(-p)+Real.sin (frequency m k*T)*(springScale m k*q)) =
      p*Real.cos (frequency m k*T) - springScale m k*q*Real.sin (frequency m k*T)
    ring

def terminalPosition (m k T q p : ℝ) : ℝ := (flow m k T (q,p)).1

theorem terminalPosition_formula {m k : ℝ} (hm : 0 < m) (hk : 0 < k) (T q p : ℝ) :
    terminalPosition m k T q p =
      q * Real.cos (frequency m k*T) + (p/springScale m k) * Real.sin (frequency m k*T) :=
  congrArg Prod.fst (actual_flow_qp_formula hm hk T q p)

theorem terminalPosition_hasDerivAt_momentum {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (T q p : ℝ) :
    HasDerivAt (terminalPosition m k T q)
      (Real.sin (frequency m k*T)/springScale m k) p := by
  let c := Real.cos (frequency m k*T)
  let s := Real.sin (frequency m k*T)
  let b := springScale m k
  have h : HasDerivAt (fun p' : ℝ => q*c+(p'/b)*s) ((1/b)*s) p :=
    (((hasDerivAt_id p).div_const b).mul_const s).const_add (q*c)
  have he : (fun p' : ℝ => q*c+(p'/b)*s) = terminalPosition m k T q :=
    funext (fun p' => (terminalPosition_formula hm hk T q p').symm)
  rw [he] at h
  refine h.congr_deriv ?_
  dsimp [s,b]
  ring

def shootingMomentum (m k T q y : ℝ) : ℝ :=
  springScale m k * (y - q * Real.cos (frequency m k*T)) / Real.sin (frequency m k*T)

theorem terminalPosition_eq_iff_momentum {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {T q y p : ℝ} (hn : Real.sin (frequency m k*T) ≠ 0) :
    terminalPosition m k T q p = y ↔ p = shootingMomentum m k T q y := by
  have hb := (springScale_pos hm hk).ne'
  rw [terminalPosition_formula hm hk]
  constructor
  · intro h
    unfold shootingMomentum
    apply (eq_div_iff hn).2
    have he : (p/springScale m k)*Real.sin (frequency m k*T) =
        y-q*Real.cos (frequency m k*T) := by linarith only [h]
    calc
      _ = springScale m k * ((p/springScale m k)*Real.sin (frequency m k*T)) := by
        field_simp [hb]
      _ = _ := congrArg (fun z : ℝ => springScale m k*z) he
  · rintro rfl
    unfold shootingMomentum
    field_simp [hb,hn]
    ring

theorem terminalPosition_nonresonant_existsUnique {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {T : ℝ} (hn : Real.sin (frequency m k*T) ≠ 0) (q y : ℝ) :
    ∃! p : ℝ, terminalPosition m k T q p = y :=
  ⟨shootingMomentum m k T q y, (terminalPosition_eq_iff_momentum hm hk hn).2 rfl,
    fun _ hp => (terminalPosition_eq_iff_momentum hm hk hn).1 hp⟩

theorem terminalPosition_resonant_iff {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {T : ℝ} (h : Real.sin (frequency m k*T) = 0) (q y p : ℝ) :
    terminalPosition m k T q p = y ↔ y = q * Real.cos (frequency m k*T) := by
  rw [terminalPosition_formula hm hk,h,mul_zero,add_zero,eq_comm]

theorem terminalPosition_resonant_momentum_fiber {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {T : ℝ} (h : Real.sin (frequency m k*T) = 0) (q y : ℝ) :
    {p | terminalPosition m k T q p = y} =
      if y = q * Real.cos (frequency m k*T) then (Set.univ : Set ℝ) else ∅ := by
  by_cases hq : y = q * Real.cos (frequency m k*T)
  · rw [if_pos hq]
    ext p
    exact ⟨fun _ => Set.mem_univ p,fun _ => (terminalPosition_resonant_iff hm hk h q y p).2 hq⟩
  · rw [if_neg hq]
    ext p
    exact ⟨fun hp => (hq ((terminalPosition_resonant_iff hm hk h q y p).1 hp)).elim,
      fun hp => (Set.notMem_empty p hp).elim⟩

theorem terminalPosition_resonance_clock {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    (T : ℝ) :
    Real.sin (frequency m k*T) = 0 ↔ ∃ n : ℤ, T = (n:ℝ)*Real.pi/frequency m k := by
  have hω := (frequency_pos hm hk).ne'
  constructor
  · intro hz
    obtain ⟨n,hn⟩ := (Real.sin_eq_zero_iff (x := frequency m k*T)).1 hz
    refine ⟨n,(eq_div_iff hω).2 ?_⟩
    simpa only [mul_comm T (frequency m k)] using hn.symm
  · rintro ⟨n,hn⟩
    apply (Real.sin_eq_zero_iff (x := frequency m k*T)).2
    refine ⟨n,?_⟩
    have hp := (eq_div_iff hω).1 hn
    simpa only [mul_comm T (frequency m k)] using hp.symm

#print axioms actual_flow_qp_formula
#print axioms terminalPosition_hasDerivAt_momentum
#print axioms terminalPosition_eq_iff_momentum
#print axioms terminalPosition_nonresonant_existsUnique
#print axioms terminalPosition_resonant_momentum_fiber
#print axioms terminalPosition_resonance_clock
end CannasHarness.Chapter19ActualOscillatorPositionShooting
