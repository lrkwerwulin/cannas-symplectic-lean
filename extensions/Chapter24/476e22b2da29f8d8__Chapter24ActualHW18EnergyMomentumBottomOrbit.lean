import CannasHarness.Chapter24ActualHW18EnergyMomentumTopology
import CannasHarness.Chapter24ActualHW18ActualRelativeEquilibriumMotion

/-! The lower attained fiber is the range in phase space of a single
genuine horizontal relative equilibrium, with signed angular speed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Bundle Function
namespace CannasHarness.Smooth.Ch24HW18

local instance bottomOrbitFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩

theorem actualEnergyMomentumBottom_is_horizontal_orbit {j c : ℝ} (hj : j ≠ 0)
    (hc : c ∈ AxialHeightDomain) (hm : IsMinOn (sphericalEffectiveHeightPotential j) (Ioo (-1) 1) c)
    (t₀ : ℝ) :
    ∃ p : MomentumLevel j,
      IsActualReducedPendulumEquilibrium hj (pendulumOrbitProjection p) ∧
      IsActualOriginalSphericalPendulumIntegralCurveOn (fun t => (actualPendulumRelativeOrbit hj p t₀ t).val) univ ∧
      range (fun t : ℝ => (actualPendulumRelativeOrbit hj p t₀ t).val) =
        {q : Phase | actualSphericalEnergyMomentum q = (sphericalEffectiveHeightPotential j c,j)} ∧
      range (fun t : ℝ => (actualPendulumRelativeOrbit hj p t₀ t).val.proj) =
        {q : Sphere | axialHeight q = c} := by
  let v := sphericalEffectiveHeightPotential j c
  let e := actualPendulumLevelHeightProduct hj
  let B := actualEnergyMomentumBottomCircle hj hc hm
  let p : MomentumLevel j := (actualEnergyMomentumNestedLevel j v (B 1)).val
  have hp : (e p).2 = (⟨c,hc⟩,0) :=
    actualEnergyMomentumBottom_reduced_eq hj hc hm (actualEnergyMomentumProductCoordinates hj v (B 1)).2
  have heq : IsActualReducedPendulumEquilibrium hj (pendulumOrbitProjection p) := by
    apply (actualReducedPendulumEquilibrium_coordinates hj (pendulumOrbitProjection p)).mpr
    change (actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)).2 = 0 ∧
      sphericalHeightPotentialSlope j (actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)).1.val = 0
    rw [actualPendulumLevelHeightProduct_projection hj p,hp]
    exact ⟨rfl,sphericalHeightPotentialSlope_eq_zero_at_minimum j hc hm⟩
  refine ⟨p,heq,actualPendulumRelativeOrbit_is_original hj p heq t₀,?_,?_⟩
  · let a := actualPendulumRelativeRotationRate hj p
    let G : ℝ → Circle := fun t => Circle.exp ((t-t₀)*a)*(e p).1
    have hG : Surjective G := actualPendulumNonzeroRotation_surjective (e p).1 a t₀
      (actualPendulumRelativeRotationRate_ne_zero hj p)
    have ht : (fun t : ℝ => (actualPendulumRelativeOrbit hj p t₀ t).val) =
       (fun g : Circle => (B g).val) ∘ G := by
      funext t
      have h := actualPendulumMomentumRotation_in_varyingAngle hj p ((t-t₀)*a)
      change (actualPendulumRelativeOrbit hj p t₀ t).val =
        actualLevelCoordinateParameter j (G t,(e p).2) at h
      rw [hp] at h
      exact h.trans (actualEnergyMomentumBottomCircle_parameter hj hc hm (G t)).symm
    rw [ht,range_comp,hG.range_eq,image_univ]
    ext q
    constructor
    · rintro ⟨g,rfl⟩
      exact (B g).property
    · intro hq
      obtain ⟨g,hg⟩ := B.surjective ⟨q,hq⟩
      exact ⟨g,congrArg Subtype.val hg⟩
  · have hz : axialHeight p.val.proj = c := by
      rw [actualPendulumLevelHeightProduct_base hj,axialHeight_sphereTurn,bandMeridian_height]
      exact congrArg (fun y : PendulumReducedCoordinates => y.1.val) hp
    rw [actualPendulumRelativeOrbit_projects_to_whole_latitude hj,hz]

#print axioms actualEnergyMomentumBottom_is_horizontal_orbit
end CannasHarness.Smooth.Ch24HW18
