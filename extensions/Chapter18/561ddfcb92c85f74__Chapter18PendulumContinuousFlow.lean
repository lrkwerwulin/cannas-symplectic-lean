import CannasHarness.Chapter18PendulumFlowLaw
import Mathlib.Analysis.ODE.Gronwall
import CannasHarness.Chapter18PendulumStability

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology Metric
namespace CannasHarness.Smooth.Ch18PendulumContinuousFlow
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumComplete Ch18PendulumFlowLaw

theorem flow_dist_forward (t : ℝ) (ht : 0 ≤ t) (x y : Plane) :
    dist (flow t x) (flow t y) ≤ dist x y * Real.exp t := by
  have h := dist_le_of_trajectories_ODE
    (a := 0) (b := t) (v := fun _ => field)
    (f := fun u => flow u x) (g := fun u => flow u y) (δ := dist x y)
    (fun _ => field_globally_one_lipschitz)
    (fun u _ => (flow_deriv x u).continuousAt.continuousWithinAt)
    (fun u _ => (flow_deriv x u).hasDerivWithinAt)
    (fun u _ => (flow_deriv y u).continuousAt.continuousWithinAt)
    (fun u _ => (flow_deriv y u).hasDerivWithinAt)
    (by rw [flow_zero, flow_zero]) t ⟨ht, le_rfl⟩
  simpa using h

theorem flow_neg_deriv (x : Plane) (t : ℝ) :
    HasDerivAt (fun u => flow (-u) x) (-field (flow (-t) x)) t := by
  have hneg : HasDerivAt (fun u : ℝ => -u) (-1) t := (hasDerivAt_id t).neg
  have hh := (flow_deriv x (-t)).scomp t hneg
  rw [neg_one_smul] at hh
  exact hh

theorem flow_dist_backward (t : ℝ) (ht : 0 ≤ t) (x y : Plane) :
    dist (flow (-t) x) (flow (-t) y) ≤ dist x y * Real.exp t := by
  have hlip : LipschitzWith 1 (fun q => -field q) :=
    by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      rw [dist_neg_neg]
      exact field_globally_one_lipschitz.dist_le_mul a b
  have h := dist_le_of_trajectories_ODE
    (a := 0) (b := t) (v := fun _ q => -field q)
    (f := fun u => flow (-u) x) (g := fun u => flow (-u) y) (δ := dist x y)
    (fun _ => hlip)
    (fun u _ => (flow_neg_deriv x u).continuousAt.continuousWithinAt)
    (fun u _ => (flow_neg_deriv x u).hasDerivWithinAt)
    (fun u _ => (flow_neg_deriv y u).continuousAt.continuousWithinAt)
    (fun u _ => (flow_neg_deriv y u).hasDerivWithinAt)
    (by simp only [neg_zero, flow_zero, le_refl]) t ⟨ht, le_rfl⟩
  simpa using h

theorem flow_dist (t : ℝ) (x y : Plane) :
    dist (flow t x) (flow t y) ≤ dist x y * Real.exp |t| := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact flow_dist_forward t ht x y
  · rw [abs_of_nonpos ht]
    simpa only [neg_neg] using flow_dist_backward (-t) (by linarith) x y

theorem flow_joint_continuous : Continuous (fun z : ℝ × Plane => flow z.1 z.2) := by
  rw [continuous_iff_continuousAt]
  intro z
  apply tendsto_iff_dist_tendsto_zero.mpr
  have h₁ : Tendsto (fun w : ℝ × Plane => dist w.2 z.2 * Real.exp |w.1|) (𝓝 z) (𝓝 0) := by
    have h : Continuous (fun w : ℝ × Plane => dist w.2 z.2 * Real.exp |w.1|) :=
      (continuous_snd.dist continuous_const).mul (Real.continuous_exp.comp (continuous_fst.abs))
    simpa [ContinuousAt] using h.continuousAt (x := z)
  have htime : Continuous (fun t => flow t z.2) :=
    continuous_iff_continuousAt.mpr fun t => (flow_deriv z.2 t).continuousAt
  have h₂ : Tendsto (fun w : ℝ × Plane => dist (flow w.1 z.2) (flow z.1 z.2)) (𝓝 z) (𝓝 0) := by
    have h : Continuous (fun w : ℝ × Plane => dist (flow w.1 z.2) (flow z.1 z.2)) :=
      (htime.comp continuous_fst).dist continuous_const
    simpa [ContinuousAt] using h.continuousAt (x := z)
  have h₃ := h₁.add h₂
  rw [zero_add] at h₃
  apply squeeze_zero (fun _ => dist_nonneg) _ h₃
  intro w
  exact (dist_triangle _ (flow w.1 z.2) _).trans
    (add_le_add_left (flow_dist w.1 w.2 z.2) _)

/-- Each time-slice is an actual homeomorphism, with inverse the negative time. -/
def flowHomeomorph (t : ℝ) : Plane ≃ₜ Plane where
  toFun := flow t
  invFun := flow (-t)
  left_inv x := by rw [← flow_add, add_neg_cancel, flow_zero]
  right_inv x := by rw [← flow_add, neg_add_cancel, flow_zero]
  continuous_toFun := flow_joint_continuous.comp (continuous_const.prodMk continuous_id)
  continuous_invFun := flow_joint_continuous.comp (continuous_const.prodMk continuous_id)

theorem flow_energy (t : ℝ) (x : Plane) : energy (flow t x) = energy x := by
  rcases le_total 0 t with ht | ht
  · have h := Ch18PendulumStability.energy_conserved_on_global_curve _ (flow_integral x) t ht
    rwa [flow_zero] at h
  · have h := Ch18PendulumStability.energy_conserved_on_global_curve _ (flow_integral (flow t x))
      (-t) (neg_nonneg.mpr ht)
    rw [← flow_add, add_neg_cancel, flow_zero, flow_zero] at h
    exact h.symm

#print axioms flow_dist
#print axioms flow_joint_continuous
#print axioms flowHomeomorph
#print axioms flow_energy
end CannasHarness.Smooth.Ch18PendulumContinuousFlow
