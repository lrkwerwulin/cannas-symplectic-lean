import CannasHarness.Chapter25ActualDoubledParticleOrbitCone

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CannasHarness.Smooth.Ch25Conifold
namespace CannasHarness.Independent.Ch25ParticleOrbit

private abbrev P := (ℂ × ℂ) × (ℂ × ℂ)
private def L (p : P) : ℝ :=
  (p.1.1.re*p.1.2.im - p.1.2.re*p.1.1.im) +
  (p.2.1.re*p.2.2.im - p.2.2.re*p.2.1.im)
private abbrev A := {p : P // L p = 0}
private abbrev C := {m : P // m.1.1*m.2.2 - m.1.2*m.2.1 = 0}
private def pos (p : ℂ × ℂ) : ℂ := (p.1+Complex.I*p.2)/(Real.sqrt 2 : ℂ)
private def neg (p : ℂ × ℂ) : ℂ := (p.1-Complex.I*p.2)/(Real.sqrt 2 : ℂ)
private def literalOuter (p : P) : P :=
  ((pos p.1*neg p.1,pos p.1*neg p.2),(pos p.2*neg p.1,pos p.2*neg p.2))

local instance : MulAction Circle A := angularZeroRotationAction

theorem literal_particle_zero_angular_orbit_cones :
    let ordinary := MulAction.orbitRel Circle A
    let doubled := @MulAction.orbitRel Circle A _ doubledAngularRotations
    ∃ e : Quotient ordinary ≃ₜ C, ∃ ed : Quotient doubled ≃ₜ C,
      (∀ p : A, (e (Quotient.mk ordinary p)).val = literalOuter p.val) ∧
      (∀ p : A, (ed (Quotient.mk doubled p)).val = literalOuter p.val) ∧
      (e (Quotient.mk ordinary (⟨0,by simp [L]⟩ : A))).val = 0 ∧
      (ed (Quotient.mk doubled (⟨0,by simp [L]⟩ : A))).val = 0 := by
  dsimp only
  have he (p : A) :
      (angularParticleConeHomeomorph (angularParticleOrbitMk p)).val = literalOuter p.val := by
    simpa only [literalOuter,pos,neg,outer,twoParticlePhaseEquiv_formula] using
      angularParticleConeHomeomorph_outer p
  exact ⟨angularParticleConeHomeomorph,doubledAngularParticleConeHomeomorph,
    he,he,congrArg Subtype.val angularParticleConeHomeomorph_zero,
    congrArg Subtype.val doubledAngularParticleConeHomeomorph_zero⟩

theorem literal_doubled_angle_ineffective_action :
    (∀ (z : Circle) (p : A), doubledAngularRotations.smul z p = z^2 • p) ∧
      (∃ z : Circle, z ≠ 1 ∧ ∀ p : A, doubledAngularRotations.smul z p = p) :=
  ⟨fun _ _ => rfl,doubledAngular_nontrivial_ineffective_element⟩

#print axioms literal_particle_zero_angular_orbit_cones
#print axioms literal_doubled_angle_ineffective_action
end CannasHarness.Independent.Ch25ParticleOrbit
