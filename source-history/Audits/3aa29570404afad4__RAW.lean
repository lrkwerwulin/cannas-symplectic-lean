import CannasHarness.Chapter19ActualOscillatorShootingGenerator

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped ContDiff

namespace CannasAudit.Ch19ActualOscillatorSignedGenerator
open CannasHarness.Chapter18ActualOscillatorFlow
open CannasHarness.Chapter19ActualOscillatorPositionShooting
open CannasHarness.Chapter19ActualOscillatorBoundaryPaths
open CannasHarness.Chapter19ActualOscillatorShootingGenerator

theorem raw_true_path_boundary_sign {m k a b q y : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hab : a ≤ b)
    (hs : Real.sin (frequency m k*(b-a)) ≠ 0) (z : ℝ → ℝ × ℝ)
    (hz : ActualFixedPositionProblem m k a b q y z) (u v : ℝ) :
    fderiv ℝ (twistedShootingGenerator m k (b-a)) (q,y) (u,v) =
      (z a).2*u - (z b).2*v := by
  rw [generator_derivative_on_true_fixed_position_path hm hk hab hs z hz,
    signedEndpointCovector_apply]

theorem raw_quarter_turn_reflects_outgoing_momentum {m k T : ℝ}
    (hm : 0 < m) (hk : 0 < k) (hT : frequency m k*T = Real.pi/2) :
    flow m k T (2,3*springScale m k) = (3,-(2*springScale m k)) ∧
    fderiv ℝ (twistedShootingGenerator m k T) (2,3) (1,0) = 3*springScale m k ∧
    fderiv ℝ (twistedShootingGenerator m k T) (2,3) (0,1) = 2*springScale m k := by
  have hs : Real.sin (frequency m k*T) ≠ 0 := by
    rw [hT,Real.sin_pi_div_two]
    exact one_ne_zero
  have hb := (springScale_pos hm hk).ne'
  constructor
  · have hf := actual_flow_qp_formula hm hk T 2 (3*springScale m k)
    rw [hT,Real.cos_pi_div_two,Real.sin_pi_div_two] at hf
    refine hf.trans (Prod.ext ?_ ?_)
    · simp [hb]
    · ring
  · have hIn : shootingMomentum m k T 2 3 = 3*springScale m k := by
      simp only [shootingMomentum,hT,Real.cos_pi_div_two,Real.sin_pi_div_two,
        mul_zero,sub_zero,div_one]
      exact mul_comm _ _
    have hOut : outgoingMomentum m k T 2 3 = -(2*springScale m k) := by
      simp only [outgoingMomentum,hT,Real.cos_pi_div_two,Real.sin_pi_div_two,
        mul_zero,zero_sub,div_one]
      ring
    rw [(shootingGenerator_hasFDerivAt hs ((2,3) : PositionPair)).fderiv]
    simp only [signedEndpointCovector_apply]
    constructor
    · rw [hIn,mul_one,mul_zero,sub_zero]
    · rw [hOut,mul_zero,mul_one,zero_sub,neg_neg]

theorem raw_actual_half_period_has_two_covectors_over_zero {m k T : ℝ}
    (hm : 0 < m) (hk : 0 < k) (n : ℤ) (hT : T = (n : ℝ)*Real.pi/frequency m k) :
    ∃ c₀ c₁ : ((ℝ × ℝ) →L[ℝ] ℝ),
      ((0,0),c₀) ∈ oscillatorTwistedTimeGraph m k T ∧
      ((0,0),c₁) ∈ oscillatorTwistedTimeGraph m k T ∧
      c₀ (1,0) = 0 ∧ c₁ (1,0) = 1 := by
  have hs := (terminalPosition_resonance_clock hm hk T).2 ⟨n,hT⟩
  let V : ℝ → PositionCovector := fun p => signedEndpointCovector p (flow m k T (0,p)).2
  have hV (p : ℝ) : ((0,0),V p) ∈ oscillatorTwistedTimeGraph m k T := by
    have hp : (flow m k T (0,p)).1 = 0 :=
      (terminalPosition_resonant_iff hm hk hs 0 0 p).2 (by simp)
    exact ⟨(0,p),Prod.ext (Prod.ext rfl hp) rfl⟩
  exact ⟨V 0,V 1,hV 0,hV 1,by simp [V,signedEndpointCovector_apply],
    by simp [V,signedEndpointCovector_apply]⟩

#print axioms raw_true_path_boundary_sign
#print axioms raw_quarter_turn_reflects_outgoing_momentum
#print axioms raw_actual_half_period_has_two_covectors_over_zero
end CannasAudit.Ch19ActualOscillatorSignedGenerator
