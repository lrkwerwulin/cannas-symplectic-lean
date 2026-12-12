import CannasHarness.Chapter18PendulumComplete

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Metric
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumFlowLaw
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumComplete

/-- The canonical trajectory selected by existence and uniqueness. -/
def flow (t : ℝ) (x : Plane) : Plane :=
  (exists_global_hamiltonian_curve x).choose t

theorem flow_zero (x : Plane) : flow 0 x = x :=
  (exists_global_hamiltonian_curve x).choose_spec.1

theorem flow_integral (x : Plane) :
    IsMIntegralCurve (I := 𝓘(ℝ,Plane)) (fun t => flow t x)
      (hamiltonianVector planeSymplectic energy) :=
  (exists_global_hamiltonian_curve x).choose_spec.2

theorem flow_deriv (x : Plane) (t : ℝ) :
    HasDerivAt (fun s => flow s x) (field (flow t x)) t := by
  have h := (flow_integral x t).hasFDerivAt
  rw [hasDerivAt_iff_hasFDerivAt]
  rw [field_eq_hamiltonian]
  exact h

theorem flow_characterize (x : Plane) (γ : ℝ → Plane) (h₀ : γ 0 = x)
    (h : ∀ t, HasDerivAt γ (field (γ t)) t) : γ = fun t => flow t x := by
  have h' : IsMIntegralCurve (I := 𝓘(ℝ,Plane)) γ
      (hamiltonianVector planeSymplectic energy) := by
    intro t
    rw [← field_eq_hamiltonian]
    exact (h t).hasFDerivAt.hasMFDerivAt
  exact isMIntegralCurve_Ioo_eq_of_contMDiff_boundaryless native_hamiltonian_section_C1
    h' (flow_integral x) (h₀.trans (flow_zero x).symm)

theorem flow_add (s t : ℝ) (x : Plane) : flow (s+t) x = flow t (flow s x) := by
  have h := flow_characterize (flow s x) (fun u => flow (s+u) x)
    (by rw [add_zero]) (by
      intro u
      have hshift : HasDerivAt (fun v : ℝ => s + v) 1 u :=
        (hasDerivAt_id u).const_add s
      have hd := (flow_deriv x (s+u)).scomp u hshift
      rw [one_smul] at hd
      exact hd)
  exact congrFun h t

def deck (k : ℤ) (x : Plane) : Plane := (x.1 + (k : ℝ) * (2 * Real.pi), x.2)

theorem field_deck (k : ℤ) (x : Plane) : field (deck k x) = field x := by
  unfold field deck
  rw [Real.sin_add_int_mul_two_pi]

theorem flow_deck (k : ℤ) (t : ℝ) (x : Plane) : flow t (deck k x) = deck k (flow t x) := by
  have h := flow_characterize (deck k x) (fun s => deck k (flow s x))
    (by rw [flow_zero]) (by
      intro s
      rw [field_deck]
      exact (flow_deriv x s).add_const ((k : ℝ) * (2 * Real.pi), (0 : ℝ)) |>.congr_of_eventuallyEq
        (Eventually.of_forall fun u => by ext <;> simp [deck]))
  exact (congrFun h t).symm

#print axioms flow_add
#print axioms flow_deck
end CannasHarness.Smooth.Ch18PendulumFlowLaw
