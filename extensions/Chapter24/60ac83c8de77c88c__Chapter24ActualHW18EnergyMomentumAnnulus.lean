import CannasHarness.Chapter24ActualHW18EnergyMomentumTopology

/-! The actual cotangent projection takes the regular upper torus onto
the entire closed belt between its two turning heights. The belt itself
is the genuine spherical subspace, homeomorphic to a circle times a
closed interval, not merely an interval of possible heights. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold
open Set Function Bundle
namespace CannasHarness.Smooth.Ch24HW18

local instance energyMomentumAnnulusFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩

abbrev ActualSphericalLatitudeAnnulus (a b : ℝ) := {q : Sphere // axialHeight q ∈ Icc a b}

def actualAnnulusToAxialBand {j h : ℝ} (D : ActualSphericalTurningBand j h)
    (q : ActualSphericalLatitudeAnnulus D.lower D.upper) : AxialBand :=
  ⟨q.val,by
    intro hq
    have he := axialRadius_eq_horizontal_norm q.val
    rw [hq,norm_zero] at he
    exact (axialRadius_positive ⟨_,D.interval_mem_height q.property⟩).ne' he⟩

def actualAnnulusToSphere {j h : ℝ} (D : ActualSphericalTurningBand j h)
    (t : Circle × Icc D.lower D.upper) : ActualSphericalLatitudeAnnulus D.lower D.upper :=
  ⟨sphereTurn t.1 (bandMeridian ⟨t.2.val,D.interval_mem_height t.2.property⟩),by
    rw [axialHeight_sphereTurn,bandMeridian_height]
    exact t.2.property⟩

def actualLatitudeAnnulusHomeomorph {j h : ℝ} (D : ActualSphericalTurningBand j h) :
    (Circle × Icc D.lower D.upper) ≃ₜ ActualSphericalLatitudeAnnulus D.lower D.upper where
  toFun := actualAnnulusToSphere D
  invFun q := (bandAzimuth (actualAnnulusToAxialBand D q),⟨axialHeight q.val,q.property⟩)
  left_inv p := by
    have he := axialCoordinates_right (p.1,⟨p.2.val,D.interval_mem_height p.2.property⟩)
    apply Prod.ext
    · exact congrArg (Prod.fst : AxialCoordinates → Circle) he
    · apply Subtype.ext
      change axialHeight (sphereTurn p.1 (bandMeridian ⟨p.2.val,D.interval_mem_height p.2.property⟩)) = p.2.val
      rw [axialHeight_sphereTurn,bandMeridian_height]
  right_inv q := by
    apply Subtype.ext
    exact congrArg (fun p : AxialBand => p.val) (axialCoordinates_left (actualAnnulusToAxialBand D q))
  continuous_toFun := by
    let F : Circle × Icc D.lower D.upper → AxialCoordinates := fun x =>
      (x.1,⟨x.2.val,D.interval_mem_height x.2.property⟩)
    have hF : Continuous F :=
      continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)
    exact (continuous_subtype_val.comp
      (actualAxialBandDiffeomorph.symm.toHomeomorph.continuous.comp hF)).subtype_mk _
  continuous_invFun := by
    have hB : Continuous (actualAnnulusToAxialBand D) := continuous_subtype_val.subtype_mk _
    exact (bandAzimuth_smooth.continuous.comp hB).prodMk
      ((axialHeight_smooth.continuous.comp continuous_subtype_val).subtype_mk _)

theorem actualUpperEnergyMomentumTorus_base {j h : ℝ} (hj : j ≠ 0)
    (D : ActualSphericalTurningBand j h) (q : Circle × Circle) :
    (actualUpperEnergyMomentumTorus hj D q).val.proj = sphereTurn q.1 (bandMeridian (D.circleHeightPoint q.2)) :=
  rfl

theorem actualUpperEnergyMomentum_projection_annulus {j h : ℝ} (hj : j ≠ 0)
    (D : ActualSphericalTurningBand j h) :
    range (fun p : ActualSphericalEnergyMomentumLevel j h => p.val.proj) =
      {q : Sphere | axialHeight q ∈ Icc D.lower D.upper} := by
  ext x
  constructor
  · rintro ⟨p,rfl⟩
    obtain ⟨q,rfl⟩ := (actualUpperEnergyMomentumTorus hj D).surjective p
    change axialHeight ((actualUpperEnergyMomentumTorus hj D q).val.proj) ∈ Icc D.lower D.upper
    rw [actualUpperEnergyMomentumTorus_base,axialHeight_sphereTurn,bandMeridian_height]
    exact D.circleHeight_mem q.2
  · intro hq
    obtain ⟨q,hx⟩ := (actualLatitudeAnnulusHomeomorph D).surjective ⟨x,hq⟩
    obtain ⟨g,_,hg⟩ := D.circleHeight_surjOn q.2.property
    have hxy : D.circleHeightPoint g = ⟨q.2.val,D.interval_mem_height q.2.property⟩ := Subtype.ext hg
    refine ⟨actualUpperEnergyMomentumTorus hj D (q.1,g),?_⟩
    change (actualUpperEnergyMomentumTorus hj D (q.1,g)).val.proj = x
    rw [actualUpperEnergyMomentumTorus_base]
    change sphereTurn q.1 (bandMeridian (D.circleHeightPoint g)) = x
    rw [hxy]
    exact congrArg Subtype.val hx

#print axioms actualLatitudeAnnulusHomeomorph
#print axioms actualUpperEnergyMomentumTorus_base
#print axioms actualUpperEnergyMomentum_projection_annulus
end CannasHarness.Smooth.Ch24HW18
