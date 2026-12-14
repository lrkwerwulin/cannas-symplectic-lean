import CannasHarness.Chapter25ActualParticleAngularSymplectic
import CannasHarness.Chapter25ActualFullBalancedConeQuotient
import Mathlib.Topology.Homeomorph.Quotient

/-! The actual ordinary rotation orbit quotient of two planar particles
at literal zero angular momentum is the full determinantal cone. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function
namespace CannasHarness.Smooth.Ch25Conifold

abbrev AngularParticleOrbit := Quotient (MulAction.orbitRel Circle AngularZeroLevel)

def angularParticleOrbitMk : AngularZeroLevel → AngularParticleOrbit :=
  Quotient.mk (MulAction.orbitRel Circle AngularZeroLevel)

theorem angularParticle_balanced_sameOrbit (p q : AngularZeroLevel) :
    MulAction.orbitRel Circle AngularZeroLevel p q ↔
      MulAction.orbitRel Circle BalancedLevel
        (angularZeroPhaseHomeomorph p) (angularZeroPhaseHomeomorph q) := by
  change (∃ z : Circle, z • q = p) ↔
    (∃ z : Circle, z • angularZeroPhaseHomeomorph q = angularZeroPhaseHomeomorph p)
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨z,(angularZeroPhaseHomeomorph_equivariant z q).symm.trans
      (congrArg angularZeroPhaseHomeomorph hz)⟩
  · rintro ⟨z,hz⟩
    exact ⟨z,angularZeroPhaseHomeomorph.injective
      ((angularZeroPhaseHomeomorph_equivariant z q).trans hz)⟩

def angularParticleOrbitHomeomorph : AngularParticleOrbit ≃ₜ FullBalancedConeQuotient :=
  Homeomorph.Quotient.congr angularZeroPhaseHomeomorph angularParticle_balanced_sameOrbit

def angularParticleConeHomeomorph : AngularParticleOrbit ≃ₜ ↥matrixCone :=
  angularParticleOrbitHomeomorph.trans actualFullBalancedConeHomeomorph

theorem angularParticleConeHomeomorph_mk (p : AngularZeroLevel) :
    angularParticleConeHomeomorph (angularParticleOrbitMk p) =
      balancedToCone (angularZeroPhaseHomeomorph p) := rfl

theorem angularParticleConeHomeomorph_outer (p : AngularZeroLevel) :
    (angularParticleConeHomeomorph (angularParticleOrbitMk p)).val =
      outer (twoParticlePhaseEquiv p.val).1 (twoParticlePhaseEquiv p.val).2 := rfl

def angularParticleOrigin : AngularZeroLevel :=
  ⟨0,by simp [angularZeroLevel,angularTwo,angularOne]⟩

theorem angularParticleConeHomeomorph_zero :
    angularParticleConeHomeomorph (angularParticleOrbitMk angularParticleOrigin) =
      coneZero := by
  have he : angularZeroPhaseHomeomorph angularParticleOrigin = balancedZero :=
    Subtype.ext (twoParticlePhaseEquiv.map_zero)
  rw [angularParticleConeHomeomorph_mk,he,balancedToCone_at_zero]

#print axioms angularParticle_balanced_sameOrbit
#print axioms angularParticleOrbitHomeomorph
#print axioms angularParticleConeHomeomorph_outer
#print axioms angularParticleConeHomeomorph_zero
end CannasHarness.Smooth.Ch25Conifold
