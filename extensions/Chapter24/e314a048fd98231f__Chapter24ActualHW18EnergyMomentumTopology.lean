import CannasHarness.Chapter24ActualHW18TurningCircleSmooth
import CannasHarness.Chapter24ActualHW18RelativeEquilibriumLatitude

/-! Subspace topology of the genuine simultaneous levels of the original
cotangent energy and momentum. In particular the energy level lower
than the minimum is genuinely empty, not an extra type of torus. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle
namespace CannasHarness.Smooth.Ch24HW18

local instance energyMomentumTopologyFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩

def actualSphericalEnergyMomentum (p : Phase) : ℝ × ℝ :=
  (actualSphericalPendulumEnergy p,nativeAngularMomentum p)

abbrev ActualSphericalEnergyMomentumLevel (j h : ℝ) :=
  {p : Phase // actualSphericalEnergyMomentum p = (h,j)}

def actualEnergyMomentumNestedLevel (j h : ℝ) :
    ActualSphericalEnergyMomentumLevel j h ≃ₜ {p : MomentumLevel j // actualSphericalPendulumEnergy p.val = h} where
  toFun p := ⟨⟨p.val,congrArg Prod.snd p.property⟩,congrArg Prod.fst p.property⟩
  invFun p := ⟨p.val.val,Prod.ext p.property p.val.property⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext (Subtype.ext rfl)
  continuous_toFun := (continuous_subtype_val.subtype_mk _).subtype_mk _
  continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _

def actualSphericalLevelProductEnergy (j h : ℝ) :
    {q : PendulumLevelCoordinates // sphericalReducedHeightEnergy j q.2.1.val q.2.2 = h} ≃ₜ
      Circle × ActualReducedHeightEnergyLevel j h where
  toFun q := (q.val.1,⟨q.val.2,q.property⟩)
  invFun q := ⟨(q.1,q.2.val),q.2.property⟩
  left_inv q := Subtype.ext (Prod.eta q.val)
  right_inv _ := Prod.ext rfl (Subtype.ext rfl)
  continuous_toFun := continuous_subtype_val.fst.prodMk (continuous_subtype_val.snd.subtype_mk _)
  continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _

def actualEnergyMomentumProductCoordinates {j : ℝ} (hj : j ≠ 0) (h : ℝ) :
    ActualSphericalEnergyMomentumLevel j h ≃ₜ Circle × ActualReducedHeightEnergyLevel j h :=
  (actualEnergyMomentumNestedLevel j h).trans <|
    ((actualPendulumLevelHeightProduct hj).subtype (fun p => by
      have he := actualSphericalPendulumEnergy_descends_height_momentum hj p
      dsimp only at he
      rw [actualPendulumLevelHeightProduct_projection hj p] at he
      rw [he])).trans (actualSphericalLevelProductEnergy j h)

theorem actualEnergyMomentumCoordinates_inverse {j : ℝ} (hj : j ≠ 0) (h : ℝ)
    (q : Circle × ActualReducedHeightEnergyLevel j h) :
    ((actualEnergyMomentumProductCoordinates hj h).symm q).val =
      actualLevelCoordinateParameter j (q.1,q.2.val) := rfl

theorem actualEnergyMomentumLower_empty {j c h : ℝ} (hj : j ≠ 0)
    (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (hh : h < sphericalEffectiveHeightPotential j c) :
    IsEmpty (ActualSphericalEnergyMomentumLevel j h) := by
  refine ⟨fun p => ?_⟩
  let r := (actualEnergyMomentumProductCoordinates hj h p).2
  exact (actualHeightEnergy_no_lower_levels j hm hh r.val.1 r.val.2) r.property

def actualUpperEnergyMomentumTorus {j h : ℝ} (hj : j ≠ 0) (D : ActualSphericalTurningBand j h) :
    (Circle × Circle) ≃ₜ ActualSphericalEnergyMomentumLevel j h :=
  ((Homeomorph.refl Circle).prodCongr D.circleEnergyHomeomorph).trans
    (actualEnergyMomentumProductCoordinates hj h).symm

theorem actualUpperEnergyMomentumTorus_parameter {j h : ℝ} (hj : j ≠ 0)
    (D : ActualSphericalTurningBand j h) (q : Circle × Circle) :
    (actualUpperEnergyMomentumTorus hj D q).val =
      actualLevelCoordinateParameter j (q.1,D.circlePlane q.2) := rfl

theorem actualEnergyMomentumBottom_reduced_eq {j c : ℝ} (hj : j ≠ 0)
    (hc : c ∈ AxialHeightDomain) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (r : ActualReducedHeightEnergyLevel j (sphericalEffectiveHeightPotential j c)) :
    r.val = (⟨c,hc⟩,0) := by
  have hr := (actualHeightEnergy_bottom_level j hj hc hm r.val.1 r.val.2).mp r.property
  exact Prod.ext (Subtype.ext hr.1) hr.2

def actualEnergyMomentumBottomCircle {j c : ℝ} (hj : j ≠ 0)
    (hc : c ∈ AxialHeightDomain) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c) :
    Circle ≃ₜ ActualSphericalEnergyMomentumLevel j (sphericalEffectiveHeightPotential j c) := by
  let e := actualEnergyMomentumProductCoordinates hj (sphericalEffectiveHeightPotential j c)
  let b : ActualReducedHeightEnergyLevel j (sphericalEffectiveHeightPotential j c) :=
    ⟨(⟨c,hc⟩,0),(actualHeightEnergy_bottom_level j hj hc hm ⟨c,hc⟩ 0).2 ⟨rfl,rfl⟩⟩
  exact
    { toFun := fun g => e.symm (g,b)
      invFun := fun p => (e p).1
      left_inv := by intro g; exact congrArg Prod.fst (e.apply_symm_apply (g,b))
      right_inv := by
        intro p
        apply e.injective
        rw [e.apply_symm_apply]
        exact Prod.ext rfl (Subtype.ext (actualEnergyMomentumBottom_reduced_eq hj hc hm (e p).2).symm)
      continuous_toFun := e.symm.continuous.comp (continuous_id.prodMk continuous_const)
      continuous_invFun := e.continuous.fst }

theorem actualEnergyMomentumBottomCircle_parameter {j c : ℝ} (hj : j ≠ 0)
    (hc : c ∈ AxialHeightDomain) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (g : Circle) :
    (actualEnergyMomentumBottomCircle hj hc hm g).val = actualLevelCoordinateParameter j (g,(⟨c,hc⟩,0)) := rfl

theorem actualEnergyMomentum_nonempty_iff {j c h : ℝ} (hj : j ≠ 0)
    (hc : c ∈ AxialHeightDomain) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c) :
    Nonempty (ActualSphericalEnergyMomentumLevel j h) ↔ sphericalEffectiveHeightPotential j c ≤ h := by
  constructor
  · rintro ⟨p⟩
    exact le_of_not_gt (fun hh => (actualEnergyMomentumLower_empty hj hm hh).false p)
  · intro hh
    rcases lt_or_eq_of_le hh with hh|he
    · obtain ⟨D,_⟩ := actualSphericalTurningBand_exists j h c hj hc hh
      exact ⟨actualUpperEnergyMomentumTorus hj D (1,1)⟩
    · subst h
      exact ⟨actualEnergyMomentumBottomCircle hj hc hm 1⟩

#print axioms actualEnergyMomentumProductCoordinates
#print axioms actualEnergyMomentumLower_empty
#print axioms actualUpperEnergyMomentumTorus
#print axioms actualEnergyMomentumBottomCircle
#print axioms actualEnergyMomentum_nonempty_iff
end CannasHarness.Smooth.Ch24HW18
