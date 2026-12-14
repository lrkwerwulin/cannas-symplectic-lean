import CannasHarness.Chapter19ActualOscillatorBoundaryPaths

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set

namespace CannasAudit.Ch19ActualOscillatorFixedPositions
open CannasHarness.Chapter18ActualOscillatorFlow
open CannasHarness.Chapter19ActualOscillatorPositionShooting
open CannasHarness.Chapter19ActualOscillatorBoundaryPaths

theorem raw_actual_nonresonant_two_position_solution {m k a b q y : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hab : a ≤ b)
    (hs : Real.sin (frequency m k*(b-a)) ≠ 0) (z : ℝ → ℝ × ℝ) :
    ActualFixedPositionProblem m k a b q y z ↔
      EqOn z (fun t => flow m k (t-a)
        (q, springScale m k*(y-q*Real.cos (frequency m k*(b-a))) /
          Real.sin (frequency m k*(b-a)))) (Icc a b) :=
  actual_fixed_positions_nonresonant hm hk hab hs z

theorem raw_actual_compatible_resonant_all_momenta_distinct {m k a b q y : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hab : a ≤ b) (n : ℤ)
    (hn : b-a = (n:ℝ)*Real.pi/frequency m k)
    (hy : y = q*Real.cos (frequency m k*(b-a))) :
    (∀ p : ℝ, ActualFixedPositionProblem m k a b q y (fun t => flow m k (t-a) (q,p))) ∧
    (∀ p₁ p₂ : ℝ, EqOn (fun t => flow m k (t-a) (q,p₁))
      (fun t => flow m k (t-a) (q,p₂)) (Icc a b) ↔ p₁ = p₂) := by
  have hs := (terminalPosition_resonance_clock hm hk (b-a)).2 ⟨n,hn⟩
  constructor
  · intro p
    apply (actual_fixed_positions_resonant hm hk hab hs (shiftedOscillator m k a (q,p))).2
    exact ⟨hy,p,fun _ _ => rfl⟩
  · intro p₁ p₂
    constructor
    · intro h
      have he := h (show a ∈ Icc a b from ⟨le_rfl,hab⟩)
      change shiftedOscillator m k a (q,p₁) a = shiftedOscillator m k a (q,p₂) a at he
      rw [shiftedOscillator_initial hm hk,shiftedOscillator_initial hm hk] at he
      exact congrArg Prod.snd he
    · rintro rfl
      intro _ _
      rfl

theorem raw_actual_incompatible_resonant_no_motion {m k a b q y : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hab : a ≤ b) (n : ℤ)
    (hn : b-a = (n:ℝ)*Real.pi/frequency m k)
    (hy : y ≠ q*Real.cos (frequency m k*(b-a))) :
    ¬ ∃ z : ℝ → ℝ × ℝ, ActualFixedPositionProblem m k a b q y z := by
  have hs := (terminalPosition_resonance_clock hm hk (b-a)).2 ⟨n,hn⟩
  rintro ⟨z,hz⟩
  exact hy ((actual_fixed_positions_resonant hm hk hab hs z).1 hz).1

#print axioms raw_actual_nonresonant_two_position_solution
#print axioms raw_actual_compatible_resonant_all_momenta_distinct
#print axioms raw_actual_incompatible_resonant_no_motion
end CannasAudit.Ch19ActualOscillatorFixedPositions
