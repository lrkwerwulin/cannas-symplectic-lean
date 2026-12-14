import CannasHarness.Chapter22ActualSO3SphereOrbits

/-! The genuine orbit topology for the §22.4 rotation example.
The map to the half-line is induced by the norm; an actual coordinate ray
provides a continuous right inverse before taking the quotient. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
namespace CannasHarness.Smooth.Ch22SphereOrbits

abbrev Orbits := Quotient (MulAction.orbitRel SO3 V)
abbrev Radii := Set.Ici (0 : ℝ)
def cls (x : V) : Orbits := Quotient.mk (MulAction.orbitRel SO3 V) x

theorem cls_eq_iff (x y : V) : cls x = cls y ↔ ‖x‖ = ‖y‖ := by
  rw [cls,cls,Quotient.eq,MulAction.orbitRel_apply,MulAction.mem_orbit_iff]
  change (∃ g : SO3, rotate g y = x) ↔ ‖x‖ = ‖y‖
  exact exists_rotation_iff_equal_norm y x

def radial : Orbits → Radii :=
  Quotient.lift (fun x : V => ⟨‖x‖,norm_nonneg x⟩)
    (fun x y h => Subtype.ext ((cls_eq_iff x y).mp (Quotient.sound h)))

theorem radial_cls (x : V) : (radial (cls x)).val = ‖x‖ := rfl

theorem radial_continuous : Continuous radial :=
  continuous_quot_lift _ (continuous_norm.subtype_mk _)

private def referenceUnit : V := (EuclideanSpace.basisFun (Fin 3) ℝ) 0

private theorem referenceUnit_norm : ‖referenceUnit‖ = 1 :=
  (EuclideanSpace.basisFun (Fin 3) ℝ).orthonormal.norm_eq_one 0

private def canonical (r : Radii) : V := r.val • referenceUnit

private theorem canonical_norm (r : Radii) : ‖canonical r‖ = r.val := by
  rw [canonical,norm_smul,Real.norm_eq_abs,abs_of_nonneg r.property,referenceUnit_norm,mul_one]

/-- The declared topology is the true quotient topology, not a topology
transported from the norm coordinates. -/
def orbitsHomeomorphRadii : Orbits ≃ₜ Radii where
  toFun := radial
  invFun r := cls (canonical r)
  left_inv q := Quotient.inductionOn q (fun x => by
    change cls (canonical (radial (cls x))) = cls x
    exact (cls_eq_iff _ _).2 (canonical_norm (radial (cls x))))
  right_inv r := Subtype.ext (canonical_norm r)
  continuous_toFun := radial_continuous
  continuous_invFun := continuous_quot_mk.comp (continuous_subtype_val.smul continuous_const)

theorem orbitsHomeomorphRadii_on_vector (x : V) :
    (orbitsHomeomorphRadii (cls x)).val = ‖x‖ := rfl

#print axioms cls_eq_iff
#print axioms radial_continuous
#print axioms orbitsHomeomorphRadii
#print axioms orbitsHomeomorphRadii_on_vector
end CannasHarness.Smooth.Ch22SphereOrbits
