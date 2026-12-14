import CannasHarness.Chapter19ActualPositiveHessianQuarticEscape

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped ContDiff

namespace CannasAudit.Ch19OriginalPositiveHessianEscape
open CannasHarness.Chapter19ActualPositiveHessianQuarticEscape

theorem raw_original_legendre_test_holds_everywhere (q v : ℝ) :
    deriv (fun w : ℝ => fderiv ℝ quarticLagrangian (q,w) (0,1)) v = 1 :=
  (quartic_velocity_hessian_one q v).deriv

theorem raw_true_initial_position_and_velocity (b : ℝ) (hb : b < 1) :
    HasDerivAt (fun t : ℝ => 1/(1-t)) 1 0 ∧
    ActualQuarticEulerLagrangeOn b (fun t => 1/(1-t)) (fun t => (1/(1-t))^2) := by
  constructor
  · have h := pole_position_hasDerivAt (show (0:ℝ)<1 from zero_lt_one)
    have hv : poleVelocity 0 = 1 := by simp [polePosition,poleVelocity]
    rw [hv] at h
    exact h
  · exact actual_quartic_euler_lagrange_iff.2 (pole_is_actual_quartic_path hb)

theorem raw_even_continuous_phase_cannot_reach_one :
    ¬ ∃ x v : ℝ → ℝ, ActualQuarticEulerLagrangeOn 1 x v := by
  intro h
  exact (lt_irrefl (1:ℝ)) ((actual_quartic_euler_lagrange_exists_iff zero_le_one).1 h)

#print axioms raw_original_legendre_test_holds_everywhere
#print axioms raw_true_initial_position_and_velocity
#print axioms raw_even_continuous_phase_cannot_reach_one
end CannasAudit.Ch19OriginalPositiveHessianEscape
