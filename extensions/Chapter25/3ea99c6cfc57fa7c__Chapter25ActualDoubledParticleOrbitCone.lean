import CannasHarness.Chapter25ActualParticleOrbitCone
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! Pull the genuine particle rotations back along the square map.
The ineffective double acts on exactly the same orbits. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function
namespace CannasHarness.Smooth.Ch25Conifold

def circleDoubleAngle : Circle →* Circle where
  toFun z := z^2
  map_one' := one_pow _
  map_mul' z w := mul_pow z w 2

theorem circleDoubleAngle_surjective : Surjective circleDoubleAngle := by
  intro z
  let t : ℝ := Complex.arg (z : ℂ)/2
  refine ⟨Circle.exp t,?_⟩
  change (Circle.exp t)^2 = z
  have ht : t+t = Complex.arg (z : ℂ) := by
    unfold t
    ring
  rw [pow_two,← Circle.exp_add,ht,Circle.exp_arg]

@[reducible] def doubledAngularRotations : MulAction Circle AngularZeroLevel :=
  MulAction.compHom AngularZeroLevel circleDoubleAngle

def doubledAngularOrbitRel : Setoid AngularZeroLevel :=
  @MulAction.orbitRel Circle AngularZeroLevel _ doubledAngularRotations

abbrev DoubledAngularParticleOrbit := Quotient doubledAngularOrbitRel

def doubledAngularParticleOrbitMk : AngularZeroLevel → DoubledAngularParticleOrbit :=
  Quotient.mk doubledAngularOrbitRel

theorem doubledAngular_sameOrbit (p q : AngularZeroLevel) :
    doubledAngularOrbitRel p q ↔ MulAction.orbitRel Circle AngularZeroLevel p q := by
  change (∃ z : Circle, (circleDoubleAngle z) • q = p) ↔ (∃ z : Circle, z • q = p)
  constructor
  · rintro ⟨z,hz⟩
    exact ⟨circleDoubleAngle z,hz⟩
  · rintro ⟨w,hw⟩
    obtain ⟨z,rfl⟩ := circleDoubleAngle_surjective w
    exact ⟨z,hw⟩

theorem doubledAngularOrbitRel_eq : doubledAngularOrbitRel =
    MulAction.orbitRel Circle AngularZeroLevel :=
  Setoid.ext doubledAngular_sameOrbit

theorem doubledAngular_nontrivial_ineffective_element :
    ∃ z : Circle, z ≠ 1 ∧ ∀ p : AngularZeroLevel, doubledAngularRotations.smul z p = p := by
  refine ⟨-1,Circle.neg_ne_self 1,?_⟩
  intro p
  have h : circleDoubleAngle (-1) = 1 := by
    apply Circle.ext
    change (((-1 : Circle)^2 : Circle) : ℂ) = ((1 : Circle) : ℂ)
    norm_num [Circle.coe_neg]
  change (circleDoubleAngle (-1)) • p = p
  rw [h,one_smul]

def doubledAngularOrdinaryOrbitHomeomorph : DoubledAngularParticleOrbit ≃ₜ AngularParticleOrbit :=
  Homeomorph.Quotient.congrRight doubledAngular_sameOrbit

def doubledAngularParticleConeHomeomorph : DoubledAngularParticleOrbit ≃ₜ ↥matrixCone :=
  doubledAngularOrdinaryOrbitHomeomorph.trans angularParticleConeHomeomorph

theorem doubledAngularParticleConeHomeomorph_mk (p : AngularZeroLevel) :
    doubledAngularParticleConeHomeomorph (doubledAngularParticleOrbitMk p) =
      angularParticleConeHomeomorph (angularParticleOrbitMk p) := rfl

theorem doubledAngularParticleConeHomeomorph_zero :
    doubledAngularParticleConeHomeomorph (doubledAngularParticleOrbitMk angularParticleOrigin) =
      coneZero := angularParticleConeHomeomorph_zero

#print axioms circleDoubleAngle_surjective
#print axioms doubledAngularOrbitRel_eq
#print axioms doubledAngular_nontrivial_ineffective_element
#print axioms doubledAngularParticleConeHomeomorph_mk
#print axioms doubledAngularParticleConeHomeomorph_zero
end CannasHarness.Smooth.Ch25Conifold
