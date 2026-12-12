import CannasHarness.Chapter24ActualHW18SouthernDependentFibres
import CannasHarness.Chapter24ActualHW18ActualRelativeEquilibriumMotion

/-! The original horizontal motions through the two distinct southern
covectors. Their genuine H flows are time changes of the native J flows;
their base projections agree after actual time reversal. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle
namespace CannasHarness.Smooth.Ch24HW18

local instance southernMotionsFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

def actualAxialHorizontalLevelPoint (q : AxialBand) (j : ℝ) : MomentumLevel j :=
  ⟨actualAxialCovector q j 0,actualAxialCovector_momentum q j 0⟩

theorem actualAxialHorizontalLevelPoint_coordinates (q : AxialBand) {j : ℝ} (hj : j ≠ 0) :
    actualPendulumLevelHeightProduct hj (actualAxialHorizontalLevelPoint q j) =
      (bandAzimuth q,(bandHeight q,0)) := by
  let e := actualPendulumLevelHeightProduct hj
  let z : PendulumLevelCoordinates := (bandAzimuth q,(bandHeight q,0))
  have h : e.symm z = actualAxialHorizontalLevelPoint q j :=
    Subtype.ext (actualPendulumLevelHeightProduct_inverse hj z)
  change e (actualAxialHorizontalLevelPoint q j) = z
  rw [← h,e.apply_symm_apply]

theorem actualAxialHorizontalLevelPoint_reducedEq (q : AxialBand) {j : ℝ} (hj : j ≠ 0)
    (hV : sphericalHeightPotentialSlope j (bandHeight q).val = 0) :
    IsActualReducedPendulumEquilibrium hj (pendulumOrbitProjection (actualAxialHorizontalLevelPoint q j)) := by
  apply (actualReducedPendulumEquilibrium_coordinates hj (pendulumOrbitProjection
    (actualAxialHorizontalLevelPoint q j))).mpr
  dsimp only
  rw [actualPendulumLevelHeightProduct_projection hj,actualAxialHorizontalLevelPoint_coordinates q hj]
  exact ⟨rfl,hV⟩

theorem actualAxialHorizontalLevelPoint_relativeRate (q : AxialBand) {j : ℝ} (hj : j ≠ 0) :
    actualPendulumRelativeRotationRate hj (actualAxialHorizontalLevelPoint q j) =
      sphericalAngularSpeed j (bandHeight q).val := by
  unfold actualPendulumRelativeRotationRate
  rw [actualPendulumReducedChart_height_eq_base hj]
  exact congrArg (fun x : Sphere => sphericalAngularSpeed j (axialHeight x)) (actualAxialCovector_base q j 0)

theorem actualAxialHorizontalOrbit_explicit_base (q : AxialBand) {j : ℝ} (hj : j ≠ 0) (t : ℝ) :
    (actualPendulumRelativeOrbit hj (actualAxialHorizontalLevelPoint q j) 0 t).val.proj =
      sphereTurn (Circle.exp (t*sphericalAngularSpeed j (bandHeight q).val)*bandAzimuth q)
        (bandMeridian (bandHeight q)) := by
  let p := actualAxialHorizontalLevelPoint q j
  let e := actualPendulumLevelHeightProduct hj
  let u := (t-(0:ℝ))*actualPendulumRelativeRotationRate hj p
  have h := congrArg (fun v : Phase => v.proj) (actualPendulumMomentumRotation_in_varyingAngle hj p u)
  change (actualPendulumRelativeOrbit hj p 0 t).val.proj =
    sphereTurn (Circle.exp u*(e p).1) (bandMeridian (e p).2.1) at h
  have hE : e p = (bandAzimuth q,(bandHeight q,0)) :=
    actualAxialHorizontalLevelPoint_coordinates q hj
  rw [hE] at h
  dsimp only [u] at h
  rw [sub_zero,actualAxialHorizontalLevelPoint_relativeRate q hj] at h
  exact h

def actualSouthernPositiveMotion (q : AxialBand) (hq : axialHeight q.val < 0) (t : ℝ) : Phase :=
  let j := southernCriticalMomentum (bandHeight q)
  actualPendulumRelativeOrbit (southernCriticalMomentum_pos (bandHeight q) hq).ne'
    (actualAxialHorizontalLevelPoint q j) 0 t

def actualSouthernNegativeMotion (q : AxialBand) (hq : axialHeight q.val < 0) (t : ℝ) : Phase :=
  let j := southernCriticalMomentum (bandHeight q)
  actualPendulumRelativeOrbit (neg_ne_zero.mpr (southernCriticalMomentum_pos (bandHeight q) hq).ne')
    (actualAxialHorizontalLevelPoint q (-j)) 0 t

theorem actualAxialHorizontalOrbit_is_original_and_dependent (q : AxialBand) {j : ℝ} (hj : j ≠ 0)
    (hV : sphericalHeightPotentialSlope j (bandHeight q).val = 0) :
    let p := actualAxialHorizontalLevelPoint q j
    let H : ℝ → Phase := fun t => (actualPendulumRelativeOrbit hj p 0 t).val
    let J : ℝ → Phase := fun t => (actualPendulumMomentumRotation p t).val
    IsActualOriginalSphericalPendulumIntegralCurveOn H univ ∧
      (∀ t, ActualPendulumDifferentialsDependent (H t)) ∧
      (∀ t, MDifferentiableAt JR IP J t ∧
        IsActualSphericalPendulumMomentumVector (J t) (mfderiv JR IP J t (1 : ℝ))) ∧
      (∀ t, H t = J (t*sphericalAngularSpeed j (bandHeight q).val)) := by
  let p := actualAxialHorizontalLevelPoint q j
  have hP := actualAxialHorizontalLevelPoint_reducedEq q hj hV
  refine ⟨actualPendulumRelativeOrbit_is_original hj p hP 0,fun t => ?_,
    actualPendulumMomentumRotation_is_JHamiltonian hj p,fun t => ?_⟩
  · let y := (actualPendulumRelativeOrbit hj p 0 t).val
    have h := actualPendulumRelativeOrbit_dH_eq_dJ_multiple hj p hP 0 t
    intro hi
    have hI : ¬ ActualPendulumDifferentialsDependent y := fun hd => hd hi
    exact ((actualPendulumDifferentials_independent_iff y).mp hI).2 _ h
  · change (actualPendulumRelativeOrbit hj p 0 t).val =
      (actualPendulumMomentumRotation p (t*sphericalAngularSpeed j (bandHeight q).val)).val
    unfold actualPendulumRelativeOrbit
    rw [sub_zero,actualAxialHorizontalLevelPoint_relativeRate q hj]

theorem actualSouthernMotions_original_and_dependent (q : AxialBand) (hq : axialHeight q.val < 0) :
    actualSouthernPositiveMotion q hq 0 = actualSouthernPositiveDependencePoint q ∧
    actualSouthernNegativeMotion q hq 0 = actualSouthernNegativeDependencePoint q ∧
    IsActualOriginalSphericalPendulumIntegralCurveOn (actualSouthernPositiveMotion q hq) univ ∧
    IsActualOriginalSphericalPendulumIntegralCurveOn (actualSouthernNegativeMotion q hq) univ ∧
    (∀ t, ActualPendulumDifferentialsDependent (actualSouthernPositiveMotion q hq t)) ∧
    (∀ t, ActualPendulumDifferentialsDependent (actualSouthernNegativeMotion q hq t)) := by
  let z := bandHeight q
  let j := southernCriticalMomentum z
  have hp : j ≠ 0 := (southernCriticalMomentum_pos z hq).ne'
  have hm : -j ≠ 0 := neg_ne_zero.mpr hp
  have hP := (southernCriticalMomentum_slope_iff z hq j).mpr (Or.inl rfl)
  have hM := (southernCriticalMomentum_slope_iff z hq (-j)).mpr (Or.inr rfl)
  have h₁ := actualAxialHorizontalOrbit_is_original_and_dependent q hp hP
  have h₂ := actualAxialHorizontalOrbit_is_original_and_dependent q hm hM
  exact ⟨congrArg Subtype.val (actualPendulumRelativeOrbit_start hp (actualAxialHorizontalLevelPoint q j) 0),
    congrArg Subtype.val (actualPendulumRelativeOrbit_start hm (actualAxialHorizontalLevelPoint q (-j)) 0),
    h₁.1,h₂.1,h₁.2.1,h₂.2.1⟩

theorem actualSouthernMotions_reverse_same_latitude (q : AxialBand) (hq : axialHeight q.val < 0) :
    (∀ t, (actualSouthernNegativeMotion q hq t).proj = (actualSouthernPositiveMotion q hq (-t)).proj) ∧
    (range (fun t => (actualSouthernPositiveMotion q hq t).proj) =
      {x : Sphere | axialHeight x = axialHeight q.val}) ∧
    (range (fun t => (actualSouthernNegativeMotion q hq t).proj) =
      {x : Sphere | axialHeight x = axialHeight q.val}) := by
  let z := bandHeight q
  let j := southernCriticalMomentum z
  have hp : j ≠ 0 := (southernCriticalMomentum_pos z hq).ne'
  have hm : -j ≠ 0 := neg_ne_zero.mpr hp
  refine ⟨fun t => ?_,?_,?_⟩
  · change (actualPendulumRelativeOrbit hm (actualAxialHorizontalLevelPoint q (-j)) 0 t).val.proj =
      (actualPendulumRelativeOrbit hp (actualAxialHorizontalLevelPoint q j) 0 (-t)).val.proj
    rw [actualAxialHorizontalOrbit_explicit_base q hm,actualAxialHorizontalOrbit_explicit_base q hp]
    unfold sphericalAngularSpeed
    rw [neg_div,mul_neg,neg_mul]
  · change range (fun t => (actualPendulumRelativeOrbit hp (actualAxialHorizontalLevelPoint q j) 0 t).val.proj) = _
    rw [actualPendulumRelativeOrbit_projects_to_whole_latitude hp]
    rw [show (actualAxialHorizontalLevelPoint q j).val.proj = q.val from actualAxialCovector_base q j 0]
  · change range (fun t => (actualPendulumRelativeOrbit hm (actualAxialHorizontalLevelPoint q (-j)) 0 t).val.proj) = _
    rw [actualPendulumRelativeOrbit_projects_to_whole_latitude hm]
    rw [show (actualAxialHorizontalLevelPoint q (-j)).val.proj = q.val from actualAxialCovector_base q (-j) 0]

theorem actualSouthernMotions_are_reparametrized_native_momentum_flows
    (q : AxialBand) (hq : axialHeight q.val < 0) :
    let j := southernCriticalMomentum (bandHeight q)
    let a := sphericalAngularSpeed j (bandHeight q).val
    let JP : ℝ → Phase := fun t => (actualPendulumMomentumRotation (actualAxialHorizontalLevelPoint q j) t).val
    let JM : ℝ → Phase := fun t => (actualPendulumMomentumRotation (actualAxialHorizontalLevelPoint q (-j)) t).val
    0 < a ∧
      (∀ t, MDifferentiableAt JR IP JP t ∧
        IsActualSphericalPendulumMomentumVector (JP t) (mfderiv JR IP JP t (1 : ℝ))) ∧
      (∀ t, MDifferentiableAt JR IP JM t ∧
        IsActualSphericalPendulumMomentumVector (JM t) (mfderiv JR IP JM t (1 : ℝ))) ∧
      (∀ t, actualSouthernPositiveMotion q hq t = JP (t*a) ∧
        actualSouthernNegativeMotion q hq t = JM (-(t*a))) := by
  let z := bandHeight q
  let j := southernCriticalMomentum z
  have hpos : 0 < j := southernCriticalMomentum_pos z hq
  have hp : j ≠ 0 := hpos.ne'
  have hm : -j ≠ 0 := neg_ne_zero.mpr hp
  have hP := (southernCriticalMomentum_slope_iff z hq j).mpr (Or.inl rfl)
  have hM := (southernCriticalMomentum_slope_iff z hq (-j)).mpr (Or.inr rfl)
  have H₁ := actualAxialHorizontalOrbit_is_original_and_dependent q hp hP
  have H₂ := actualAxialHorizontalOrbit_is_original_and_dependent q hm hM
  refine ⟨div_pos hpos (axialRadicand_positive z),H₁.2.2.1,H₂.2.2.1,fun t => ⟨H₁.2.2.2 t,?_⟩⟩
  have e : t*sphericalAngularSpeed (-j) z.val = -(t*sphericalAngularSpeed j z.val) := by
    unfold sphericalAngularSpeed
    rw [neg_div,mul_neg]
  exact (H₂.2.2.2 t).trans (congrArg (fun s => (actualPendulumMomentumRotation
    (actualAxialHorizontalLevelPoint q (-j)) s).val) e)

#print axioms actualSouthernMotions_are_reparametrized_native_momentum_flows
#print axioms actualAxialHorizontalLevelPoint_reducedEq
#print axioms actualAxialHorizontalOrbit_is_original_and_dependent
#print axioms actualSouthernMotions_original_and_dependent
#print axioms actualSouthernMotions_reverse_same_latitude
end CannasHarness.Smooth.Ch24HW18
