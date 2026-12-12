import CannasHarness.Chapter18PendulumNativeStability

/-! HW13(c), literal normalized simple pendulum on the original native T*S¹:
exactly two critical points, their critical values and equilibrium stability. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Set Filter Topology Bundle
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch18PendulumNativeCritical
open Ch26TorusTranslation Ch18PendulumAngularFiber Ch18PendulumAngularSmooth
open Ch18OscillatorComplete Ch18PendulumPhase Ch18PendulumCotangentCover
open Ch18PendulumNativeComplete Ch18PendulumNativeStability

theorem original_critical_at_cover_iff (x : Plane) :
    mfderiv 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ) (Ch18Simple.pendulumEnergy 1 1)
      (angularCover x) = 0 ↔
    mfderiv 𝓘(ℝ,Plane) 𝓘(ℝ,ℝ) energy x = 0 := by
  constructor
  · intro h
    apply ContinuousLinearMap.ext
    intro v
    have he := normalized_energy_chain x v
    rw [h] at he
    exact he
  · intro h
    apply ContinuousLinearMap.ext
    intro w
    obtain ⟨v,hv⟩ := angularCover_deriv_surjective x w
    rw [←hv]
    exact (normalized_energy_chain x v).symm.trans
      (congrArg (fun L : Plane →L[ℝ] ℝ => L v) h)

theorem angularCover_lower_class (x : Plane) (hp : x.2=0)
    (n : ℤ) (hθ : (n:ℝ)*(2*Real.pi)=x.1) :
    angularCover x = lowerPoint := by
  apply angularCylinderEquiv.injective
  change toCylinder (fromCylinder (Circle.exp x.1,x.2)) =
    toCylinder (fromCylinder (Circle.exp 0,0))
  rw [toCylinder_fromCylinder,toCylinder_fromCylinder,hp,←hθ,
    Circle.exp_int_mul_two_pi,Circle.exp_zero]

theorem angularCover_upper_class (x : Plane) (hp : x.2=0)
    (n : ℤ) (hθ : Real.pi+(n:ℝ)*(2*Real.pi)=x.1) :
    angularCover x = upperPoint := by
  apply angularCylinderEquiv.injective
  change toCylinder (fromCylinder (Circle.exp x.1,x.2)) =
    toCylinder (fromCylinder (Circle.exp Real.pi,0))
  rw [toCylinder_fromCylinder,toCylinder_fromCylinder,hp,←hθ,Circle.exp_add,
    Circle.exp_int_mul_two_pi,mul_one]

theorem lower_critical :
    mfderiv 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ)
      (Ch18Simple.pendulumEnergy 1 1) lowerPoint = 0 := by
  apply (original_critical_at_cover_iff ((0,0) : Plane)).mpr
  rw [critical_iff]
  norm_num

theorem upper_critical :
    mfderiv 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ)
      (Ch18Simple.pendulumEnergy 1 1) upperPoint = 0 := by
  apply (original_critical_at_cover_iff ((Real.pi,0) : Plane)).mpr
  rw [critical_iff]
  norm_num

theorem lowerPoint_ne_upperPoint : lowerPoint ≠ upperPoint := by
  intro he
  have hb := congrArg (fun p : P => p.proj) he
  change Circle.exp 0 = Circle.exp Real.pi at hb
  exact Circle.exp_pi_ne_one (hb.symm.trans Circle.exp_zero)

/-- Exhaustive classification in the actual cotangent bundle: there are
two points, not infinitely many plane representatives. -/
theorem original_critical_iff_two_points (p : P) :
    mfderiv 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ)
      (Ch18Simple.pendulumEnergy 1 1) p = 0 ↔
      p=lowerPoint ∨ p=upperPoint := by
  constructor
  · intro h
    obtain ⟨x,rfl⟩ := angularCover_surjective p
    have hc := (original_critical_at_cover_iff x).mp h
    obtain ⟨hp,hclasses⟩ := (critical_iff_two_modulo_classes x).mp hc
    rcases hclasses with ⟨n,hn⟩ | ⟨n,hn⟩
    · exact Or.inl (angularCover_lower_class x hp n hn)
    · exact Or.inr (angularCover_upper_class x hp n hn)
  · rintro (rfl|rfl)
    · exact lower_critical
    · exact upper_critical

theorem original_critical_values :
    Ch18Simple.pendulumEnergy 1 1 lowerPoint = 0 ∧
      Ch18Simple.pendulumEnergy 1 1 upperPoint = 2 := by
  constructor
  · rw [lowerPoint,original_energy_angularCover]
    norm_num
  · rw [upperPoint,original_energy_angularCover]
    norm_num

theorem original_equilibrium_base_positions :
    (lowerPoint.proj : ℂ)=1 ∧ (upperPoint.proj : ℂ)=(-1:ℂ) := by
  constructor
  · change (Circle.exp 0 : ℂ)=1
    rw [Circle.exp_zero]
    rfl
  · change (Circle.exp Real.pi : ℂ)=(-1:ℂ)
    rw [Circle.coe_exp,Complex.exp_pi_mul_I]

/-- Full original normalized HW13(c) mathematical conclusions. Completeness
and genuine native trajectories are available independently, and neither
stability sign nor critical-point exhaustiveness is assumed. -/
theorem original_homework13c :
    lowerPoint ≠ upperPoint ∧
    (∀ p : P, mfderiv 𝓘(ℝ,CotangentModel C) 𝓘(ℝ,ℝ)
      (Ch18Simple.pendulumEnergy 1 1) p=0 ↔ p=lowerPoint ∨ p=upperPoint) ∧
    Ch18Simple.pendulumEnergy 1 1 lowerPoint=0 ∧
    Ch18Simple.pendulumEnergy 1 1 upperPoint=2 ∧
    ForwardStableAt lowerPoint ∧ ¬ForwardStableAt upperPoint :=
  ⟨lowerPoint_ne_upperPoint,original_critical_iff_two_points,
    original_critical_values.1,original_critical_values.2,
    lower_equilibrium_forwardStable,upper_equilibrium_not_forwardStable⟩

#print axioms original_critical_at_cover_iff
#print axioms original_critical_iff_two_points
#print axioms original_critical_values
#print axioms original_equilibrium_base_positions
#print axioms original_homework13c
end CannasHarness.Smooth.Ch18PendulumNativeCritical
