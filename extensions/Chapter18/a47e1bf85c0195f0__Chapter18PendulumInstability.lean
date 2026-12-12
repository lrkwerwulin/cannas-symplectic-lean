import CannasHarness.Chapter18PendulumCriticalAndWidth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.Transform
import Mathlib.Analysis.Calculus.Deriv.Prod

/-! Original HW13(c): an actual global Hamiltonian separatrix gives
arbitrarily close initial points that leave a fixed neighborhood of
the upper equilibrium. This is native coordinate-plane dynamics, not
a global identification of that plane with the original T*S¹. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumInstability
open Ch18OscillatorComplete Ch18PendulumPhase

theorem sin_two_arctan (x : ℝ) :
    Real.sin (2 * Real.arctan x) = 2*x/(1+x^2) := by
  rw [Real.sin_two_mul,Real.sin_arctan,Real.cos_arctan]
  have hs : Real.sqrt (1+x^2)^2 = 1+x^2 := Real.sq_sqrt (by positivity)
  have hn : Real.sqrt (1+x^2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  field_simp
  rw [hs]

theorem cos_two_arctan (x : ℝ) :
    Real.cos (2 * Real.arctan x) = (1-x^2)/(1+x^2) := by
  rw [Real.cos_two_mul,Real.cos_sq_arctan]
  field_simp
  ring

theorem sin_four_arctan (x : ℝ) :
    Real.sin (4 * Real.arctan x) = 4*x*(1-x^2)/(1+x^2)^2 := by
  rw [show 4 * Real.arctan x = 2*(2*Real.arctan x) by ring,
    Real.sin_two_mul,sin_two_arctan,cos_two_arctan]
  field_simp
  ring

theorem cos_four_arctan (x : ℝ) :
    Real.cos (4 * Real.arctan x) = 2*((1-x^2)/(1+x^2))^2-1 := by
  rw [show 4 * Real.arctan x = 2*(2*Real.arctan x) by ring,
    Real.cos_two_mul,cos_two_arctan]

def phaseParam (x : ℝ) : Plane :=
  (Real.pi + 4 * Real.arctan x,4*x/(1+x^2))

def separatrix (t : ℝ) : Plane := phaseParam (Real.exp t)

theorem phaseParam_continuous : Continuous phaseParam :=
  (continuous_const.add (continuous_const.mul Real.continuous_arctan)).prodMk
    ((continuous_const.mul continuous_id).div
      (continuous_const.add (continuous_id.pow 2)) (fun _ => by positivity))

theorem separatrix_energy (t : ℝ) : energy (separatrix t) = 2 := by
  change (4*Real.exp t/(1+(Real.exp t)^2))^2 / 2 +
    (1-Real.cos (Real.pi + 4*Real.arctan (Real.exp t))) = 2
  rw [Real.cos_add,Real.cos_pi,Real.sin_pi,cos_four_arctan]
  field_simp
  ring

theorem separatrix_hasDerivAt (t : ℝ) :
    HasDerivAt separatrix ((separatrix t).2,-Real.sin (separatrix t).1) t := by
  have hq : HasDerivAt (fun s : ℝ => Real.pi + 4*Real.arctan (Real.exp s))
      (4*Real.exp t/(1+(Real.exp t)^2)) t := by
    apply (((Real.hasDerivAt_exp t).arctan.const_mul 4).const_add Real.pi).congr_deriv
    ring
  have hp : HasDerivAt (fun s : ℝ => 4*Real.exp s/(1+(Real.exp s)^2))
      (-Real.sin (Real.pi + 4*Real.arctan (Real.exp t))) t := by
    apply (((Real.hasDerivAt_exp t).const_mul 4).div
      (((Real.hasDerivAt_exp t).pow 2).const_add 1)
      (by change 1+(Real.exp t)^2 ≠ 0; positivity)).congr_deriv
    simp only [Pi.pow_apply]
    rw [Real.sin_add,Real.sin_pi,Real.cos_pi,sin_four_arctan]
    field_simp
    ring
  exact hq.prodMk hp

/-- A genuine global native Hamiltonian integral curve, not a supplied
ODE solution or a formal phase portrait. -/
theorem separatrix_isMIntegralCurve :
    IsMIntegralCurve (I := 𝓘(ℝ,Plane)) separatrix (hamiltonianVector planeSymplectic energy) := by
  intro t
  rw [hamiltonianVector_eq]
  exact (separatrix_hasDerivAt t).hasFDerivAt.hasMFDerivAt

theorem separatrix_zero : separatrix 0 = (2*Real.pi,2) := by
  ext
  · simp [separatrix,phaseParam,Real.arctan_one]
    ring
  · norm_num [separatrix,phaseParam]

/-- Backward-time convergence to the actual upper equilibrium in the plane. -/
theorem separatrix_tendsto_upper :
    Tendsto separatrix atBot (𝓝 ((Real.pi,0) : Plane)) := by
  have h := (phaseParam_continuous.tendsto 0).comp Real.tendsto_exp_atBot
  have hz : phaseParam 0 = ((Real.pi,0) : Plane) := by simp [phaseParam]
  rw [hz] at h
  exact h

theorem separatrix_zero_far :
    1 ≤ dist (separatrix 0) ((Real.pi,0) : Plane) := by
  rw [separatrix_zero]
  change 1 ≤ max (dist (2*Real.pi) Real.pi) (dist (2:ℝ) 0)
  exact le_max_of_le_right (by norm_num)

/-- Actual future escape from arbitrarily close initial data, with an explicit
all-time native Hamiltonian trajectory. No completeness/existence premise. -/
theorem arbitrarily_close_global_hamiltonian_curve_escapes (δ : ℝ) (hδ : 0 < δ) :
    ∃ γ : ℝ → Plane,
      IsMIntegralCurve (I := 𝓘(ℝ,Plane)) γ (hamiltonianVector planeSymplectic energy) ∧
      dist (γ 0) ((Real.pi,0) : Plane) < δ ∧
      ∃ t : ℝ,0 < t ∧ 1 ≤ dist (γ t) ((Real.pi,0) : Plane) := by
  have hclose : ∀ᶠ s in atBot,dist (separatrix s) ((Real.pi,0) : Plane) < δ :=
    (Metric.tendsto_nhds.mp separatrix_tendsto_upper) δ hδ
  obtain ⟨s,hsclose,hsneg⟩ := (hclose.and (eventually_lt_atBot (0:ℝ))).exists
  refine ⟨fun t => separatrix (t+s),separatrix_isMIntegralCurve.comp_add s,?_,
    -s,by linarith,?_⟩
  · simpa only [zero_add] using hsclose
  · simpa only [neg_add_cancel] using separatrix_zero_far

/-- Forward-time Lyapunov stability for the actual global-curve predicate.
This definition itself supplies neither trajectories nor completeness. -/
def ForwardStableAt (p : Plane) : Prop :=
  ∀ ε : ℝ,0 < ε → ∃ δ : ℝ,0 < δ ∧
    ∀ γ : ℝ → Plane,
      IsMIntegralCurve (I := 𝓘(ℝ,Plane)) γ (hamiltonianVector planeSymplectic energy) →
      dist (γ 0) p < δ → ∀ t : ℝ,0 ≤ t → dist (γ t) p < ε

theorem upper_equilibrium_not_forwardStable : ¬ ForwardStableAt (Real.pi,0) := by
  intro hs
  obtain ⟨δ,hδ,hall⟩ := hs 1 (by norm_num)
  obtain ⟨γ,hγ,hγ0,t,ht,hfar⟩ := arbitrarily_close_global_hamiltonian_curve_escapes δ hδ
  exact (not_lt_of_ge hfar) (hall γ hγ hγ0 t ht.le)

#print axioms cos_four_arctan
#print axioms sin_four_arctan
#print axioms separatrix_energy
#print axioms separatrix_hasDerivAt
#print axioms separatrix_isMIntegralCurve
#print axioms separatrix_tendsto_upper
#print axioms arbitrarily_close_global_hamiltonian_curve_escapes
#print axioms upper_equilibrium_not_forwardStable
end CannasHarness.Smooth.Ch18PendulumInstability
