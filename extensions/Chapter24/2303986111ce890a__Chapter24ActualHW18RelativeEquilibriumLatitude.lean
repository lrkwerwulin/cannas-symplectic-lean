import CannasHarness.Chapter24ActualHW18OriginalTrajectoryLocalCoordinates
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-! The original cotangent rotation with any nonzero constant angular
speed projects onto a whole, genuine sphere latitude. No pole is
parametrized by angular coordinates. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Bundle
namespace CannasHarness.Smooth.Ch24HW18

theorem axialHeight_sphereTurn (g : Circle) (q : Sphere) :
    axialHeight (sphereTurn g q) = axialHeight q := rfl

theorem actualPendulumLatitude_range (z : AxialHeightDomain) :
    Set.range (fun g : Circle => sphereTurn g (bandMeridian z)) =
      {q : Sphere | axialHeight q = z.val} := by
  ext q
  constructor
  · rintro ⟨g,rfl⟩
    exact (axialHeight_sphereTurn g (bandMeridian z)).trans (bandMeridian_height z)
  · intro hq
    change axialHeight q = z.val at hq
    have ho : horizontal q.val ≠ 0 := by
      intro h
      have hr := axialRadius_eq_horizontal_norm q
      rw [hq,h,norm_zero] at hr
      exact (axialRadius_positive z).ne' hr
    let q' : AxialBand := ⟨q,ho⟩
    have hz : bandHeight q' = z := Subtype.ext hq
    have ht := congrArg Subtype.val (axialCoordinates_left q')
    change sphereTurn (bandAzimuth q') (bandMeridian (bandHeight q')) = q at ht
    rw [hz] at ht
    exact ⟨bandAzimuth q',ht⟩

theorem actualPendulumCircle_exp_surjective : Surjective Circle.exp := by
  intro g
  refine ⟨Complex.arg (g : ℂ),?_⟩
  apply Subtype.ext
  change Complex.exp ((Complex.arg (g : ℂ) : ℂ)*Complex.I) = (g : ℂ)
  have h := Complex.norm_mul_exp_arg_mul_I (g : ℂ)
  rw [Circle.norm_coe,Complex.ofReal_one,one_mul] at h
  exact h

theorem actualPendulumNonzeroRotation_surjective (g : Circle) (a t₀ : ℝ) (ha : a ≠ 0) :
    Surjective (fun t : ℝ => Circle.exp ((t-t₀)*a)*g) := by
  intro m
  obtain ⟨θ,hθ⟩ := actualPendulumCircle_exp_surjective (m*g⁻¹)
  have he : (t₀+θ/a-t₀)*a = θ := by rw [add_sub_cancel_left,div_mul_cancel₀ _ ha]
  refine ⟨t₀+θ/a,?_⟩
  change Circle.exp ((t₀+θ/a-t₀)*a)*g = m
  rw [he,hθ]
  simp [mul_assoc]

def actualPendulumMomentumRotation {j : ℝ} (p : MomentumLevel j) (t : ℝ) : MomentumLevel j :=
  pendulumLevelTurn (Circle.exp t) p

def actualPendulumRelativeRotationRate {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) : ℝ :=
  sphericalAngularSpeed j (actualPendulumReducedChart hj (pendulumOrbitProjection p)).1

def actualPendulumRelativeOrbit {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) (t₀ t : ℝ) :
    MomentumLevel j :=
  actualPendulumMomentumRotation p ((t-t₀)*actualPendulumRelativeRotationRate hj p)

theorem actualPendulumLevelHeightProduct_base {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) :
    p.val.proj = sphereTurn (actualPendulumLevelHeightProduct hj p).1
      (bandMeridian (actualPendulumLevelHeightProduct hj p).2.1) := by
  have h := actualPendulumLevelHeightProduct_inverse hj (actualPendulumLevelHeightProduct hj p)
  rw [(actualPendulumLevelHeightProduct hj).symm_apply_apply] at h
  exact congrArg (fun q : Phase => q.proj) h

theorem actualPendulumReducedChart_height_eq_base {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) :
    (actualPendulumReducedChart hj (pendulumOrbitProjection p)).1 = axialHeight p.val.proj := by
  have h := congrArg (fun r : PendulumReducedCoordinates => r.1.val)
    (actualPendulumLevelHeightProduct_projection hj p)
  change (actualPendulumReducedChart hj (pendulumOrbitProjection p)).1 =
    (actualPendulumLevelHeightProduct hj p).2.1.val at h
  rw [h,actualPendulumLevelHeightProduct_base hj,axialHeight_sphereTurn,bandMeridian_height]

theorem actualPendulumRelativeRotationRate_ne_zero {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) :
    actualPendulumRelativeRotationRate hj p ≠ 0 :=
  sphericalAngularSpeed_ne_zero hj (actualPendulumReducedHeightMomentum hj (pendulumOrbitProjection p)).1

theorem actualPendulumMomentumRotation_in_varyingAngle {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) (t : ℝ) :
    (actualPendulumMomentumRotation p t).val =
      varyingMomentumAngle (actualPendulumLevelHeightProduct hj p).1
        ((t,(actualPendulumLevelHeightProduct hj p).2),j) := by
  let e := actualPendulumLevelHeightProduct hj
  let u := meridianCotangentPoint (e p).2.1 j (e p).2.2
  have hp := actualPendulumLevelHeightProduct_inverse hj (e p)
  rw [e.symm_apply_apply] at hp
  change p.val = cotangentTurn (e p).1 u at hp
  change cotangentTurn (Circle.exp t) p.val = cotangentTurn (Circle.exp t*(e p).1) u
  rw [hp,← cotangentTurn_mul]

theorem actualPendulumRelativeOrbit_start {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) (t₀ : ℝ) :
    actualPendulumRelativeOrbit hj p t₀ t₀ = p := by
  simp [actualPendulumRelativeOrbit,actualPendulumMomentumRotation]

theorem actualPendulumRelativeOrbit_projects_to_whole_latitude {j : ℝ} (hj : j ≠ 0)
    (p : MomentumLevel j) (t₀ : ℝ) :
    Set.range (fun t : ℝ => (actualPendulumRelativeOrbit hj p t₀ t).val.proj) =
      {q : Sphere | axialHeight q = axialHeight p.val.proj} := by
  let e := actualPendulumLevelHeightProduct hj
  let z := (e p).2.1
  let c := actualPendulumRelativeRotationRate hj p
  let B : Circle → Sphere := fun a => sphereTurn a (bandMeridian z)
  let G : ℝ → Circle := fun t => Circle.exp ((t-t₀)*c)*(e p).1
  have hz : axialHeight p.val.proj = z.val := by
    rw [actualPendulumLevelHeightProduct_base hj,axialHeight_sphereTurn,bandMeridian_height]
  have h : (fun t : ℝ => (actualPendulumRelativeOrbit hj p t₀ t).val.proj) = B ∘ G := by
    funext t
    exact congrArg (fun q : Phase => q.proj) (actualPendulumMomentumRotation_in_varyingAngle hj p ((t-t₀)*c))
  have hG : Surjective G := actualPendulumNonzeroRotation_surjective (e p).1 c t₀
    (actualPendulumRelativeRotationRate_ne_zero hj p)
  rw [h,Set.range_comp,hG.range_eq,Set.image_univ,hz]
  exact actualPendulumLatitude_range z

#print axioms actualPendulumLatitude_range
#print axioms actualPendulumCircle_exp_surjective
#print axioms actualPendulumMomentumRotation_in_varyingAngle
#print axioms actualPendulumRelativeOrbit_projects_to_whole_latitude
end CannasHarness.Smooth.Ch24HW18
