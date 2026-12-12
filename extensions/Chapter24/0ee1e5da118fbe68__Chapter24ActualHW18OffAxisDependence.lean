import CannasHarness.Chapter24ActualHW18RelativeEquilibriumDifferentials

/-! Exhaustive actual coordinates on the nonpolar cotangent bundle,
including zero angular momentum. This is an original ambient
differential criterion, not the result of assuming a nonzero reduction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open Set Function Bundle
namespace CannasHarness.Smooth.Ch24HW18

local instance offAxisDependenceFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)
local notation "JF" => 𝓘(ℝ,PendulumVaryingModel)

def actualPendulumEnergyDifferential (p : Phase) : PendulumPhaseModel →L[ℝ] ℝ :=
  mfderiv IP JR actualSphericalPendulumEnergy p

def actualPendulumMomentumDifferential (p : Phase) : PendulumPhaseModel →L[ℝ] ℝ :=
  mfderiv IP JR nativeAngularMomentum p

def ActualPendulumDifferentialsDependent (p : Phase) : Prop :=
  ¬ LinearIndependent ℝ ![actualPendulumEnergyDifferential p,actualPendulumMomentumDifferential p]

private theorem realTwoDifferentials_independent_iff
    {E : Type*} [AddCommGroup E] [Module ℝ E] (x y : E) :
    LinearIndependent ℝ ![x,y] ↔ y ≠ 0 ∧ ∀ a : ℝ, x ≠ a • y := by
  have h := linearIndependent_fin2 (K := ℝ) (f := (![x,y] : Fin 2 → E))
  change LinearIndependent ℝ ![x,y] ↔ y ≠ 0 ∧ ∀ a : ℝ, a • y ≠ x at h
  exact h.trans (and_congr_right' ⟨fun h a => (h a).symm,fun h a => (h a).symm⟩)

theorem actualPendulumDifferentials_independent_iff (p : Phase) :
    (¬ ActualPendulumDifferentialsDependent p) ↔ actualPendulumMomentumDifferential p ≠ 0 ∧
      ∀ a : ℝ, actualPendulumEnergyDifferential p ≠ a • actualPendulumMomentumDifferential p := by
  unfold ActualPendulumDifferentialsDependent
  rw [not_not]
  exact realTwoDifferentials_independent_iff (actualPendulumEnergyDifferential p)
    (actualPendulumMomentumDifferential p)

theorem actualPendulumDependent_iff_proportional_of_momentum_ne (p : Phase)
    (hJ : actualPendulumMomentumDifferential p ≠ 0) :
    ActualPendulumDifferentialsDependent p ↔
      ∃ a : ℝ, actualPendulumEnergyDifferential p = a • actualPendulumMomentumDifferential p := by
  constructor
  · intro h
    by_contra! hn
    exact ((actualPendulumDifferentials_independent_iff p).2 ⟨hJ,hn⟩) h
  · rintro ⟨a,ha⟩
    intro hn
    exact ((actualPendulumDifferentials_independent_iff p).1 (fun hh => hh hn)).2 a ha

def actualAxialCovector (q : AxialBand) (j k : ℝ) : Phase :=
  cotangentTurn (bandAzimuth q) (meridianCotangentPoint (bandHeight q) j k)

theorem actualAxialCovector_base (q : AxialBand) (j k : ℝ) :
    (actualAxialCovector q j k).proj = q.val :=
  congrArg Subtype.val (axialCoordinates_left q)

theorem actualAxialCovector_momentum (q : AxialBand) (j k : ℝ) :
    nativeAngularMomentum (actualAxialCovector q j k) = j :=
  (nativeAngularMomentum_turn _ _).trans (meridianCotangentPoint_J _ _ _)

theorem actualAxialCovector_neg (q : AxialBand) (j k : ℝ) :
    (show DualModel from (actualAxialCovector q (-j) (-k)).snd) =
      -(show DualModel from (actualAxialCovector q j k).snd) := by
  apply ContinuousLinearMap.ext
  intro v
  let w := (meridianFibreCoordinates (bandHeight q))
    (sphereTurnDerivative (bandAzimuth q)⁻¹ (sphereTurn (bandAzimuth q) (bandMeridian (bandHeight q))) v)
  change ((-j) / axialRadius (bandHeight q).val)*w.1+(-k)*w.2 =
    -((j / axialRadius (bandHeight q).val)*w.1+k*w.2)
  rw [neg_div]
  ring

theorem actualAxialCovector_angle (q : AxialBand) (j k : ℝ) :
    varyingMomentumAngle (bandAzimuth q) ((0,(bandHeight q,k)),j) = actualAxialCovector q j k := by
  simp [varyingMomentumAngle,angularMeridianPhase,actualAxialCovector]

theorem actualAxialCovector_exhausts (q : AxialBand) (p : Phase) (hp : p.proj = q.val) :
    ∃ k : ℝ, p = actualAxialCovector q (nativeAngularMomentum p) k := by
  let z := bandHeight q
  let g := bandAzimuth q
  let r := cotangentTurn g⁻¹ p
  let j := nativeAngularMomentum p
  let k := r.snd (meridianCoheightVector z)
  have hq : sphereTurn g (bandMeridian z) = p.proj :=
    (congrArg Subtype.val (axialCoordinates_left q)).trans hp.symm
  have hb : r.proj = bandMeridian z := by
    change sphereTurn g⁻¹ p.proj = bandMeridian z
    rw [← hq,sphereTurn_inv_apply]
  have hJ : r.snd (nativeAxialVelocity (bandMeridian z)) = j := by
    rw [← hb]
    exact nativeAngularMomentum_turn g⁻¹ p
  have hr : r = meridianCotangentPoint z j k :=
    Bundle.TotalSpace.ext hb (heq_of_eq (actualMeridianCovector_coordinates z r.snd j hJ))
  refine ⟨k,?_⟩
  unfold actualAxialCovector
  change p = cotangentTurn g (meridianCotangentPoint z j k)
  rw [← hr]
  change p = cotangentTurn g (cotangentTurn g⁻¹ p)
  rw [← cotangentTurn_mul,mul_inv_cancel,cotangentTurn_one]

theorem actualAxialCovector_native_differentials (q : AxialBand) (j k : ℝ) :
    let p := actualAxialCovector q j k
    let x : PendulumVaryingCoordinates := ((0,(bandHeight q,k)),j)
    let L := mfderiv JF IP (varyingMomentumAngle (bandAzimuth q)) x
    Bijective L ∧
      ∀ v : PendulumVaryingModel,
        actualPendulumMomentumDifferential p (L v) = v.2 ∧
        actualPendulumEnergyDifferential p (L v) =
          sphericalAngularSpeed j (bandHeight q).val * v.2 +
            ((1-(bandHeight q).val^2)*k*v.1.2.2 -
              ((bandHeight q).val*k^2-sphericalHeightPotentialSlope j (bandHeight q).val)*v.1.2.1) := by
  let x : PendulumVaryingCoordinates := ((0,(bandHeight q,k)),j)
  let L := mfderiv JF IP (varyingMomentumAngle (bandAzimuth q)) x
  let p := actualAxialCovector q j k
  have hp : varyingMomentumAngle (bandAzimuth q) x = p := actualAxialCovector_angle q j k
  refine ⟨varyingMomentumAngle_mfderiv_bijective _ x,fun v => ?_⟩
  have h := varyingMomentumAngle_native_differentials (bandAzimuth q) x
  dsimp only at h
  rw [hp] at h
  have hj := congrArg (fun D : PendulumVaryingModel →L[ℝ] ℝ => D v) h.2
  have hH := congrArg (fun D : PendulumVaryingModel →L[ℝ] ℝ => D v) h.1
  rw [sphericalVaryingDifferential_eval] at hH
  exact ⟨hj,hH⟩

theorem actualAxialCovector_momentumDifferential_ne_zero (q : AxialBand) (j k : ℝ) :
    actualPendulumMomentumDifferential (actualAxialCovector q j k) ≠ 0 := by
  intro hz
  have hh := ((actualAxialCovector_native_differentials q j k).2 ((0,(0,0)),1)).1
  rw [hz] at hh
  change (0 : ℝ) = 1 at hh
  norm_num at hh

theorem actualAxialCovector_dependence_iff (q : AxialBand) (j k : ℝ) :
    ActualPendulumDifferentialsDependent (actualAxialCovector q j k) ↔
      k = 0 ∧ sphericalHeightPotentialSlope j (bandHeight q).val = 0 := by
  let p := actualAxialCovector q j k
  let z := bandHeight q
  let x : PendulumVaryingCoordinates := ((0,(z,k)),j)
  let L : PendulumVaryingModel →L[ℝ] PendulumPhaseModel :=
    mfderiv JF IP (varyingMomentumAngle (bandAzimuth q)) x
  have h := actualAxialCovector_native_differentials q j k
  change Bijective L ∧ ∀ v : PendulumVaryingModel,
    actualPendulumMomentumDifferential p (L v) = v.2 ∧
    actualPendulumEnergyDifferential p (L v) =
      sphericalAngularSpeed j z.val * v.2 +
        ((1-z.val^2)*k*v.1.2.2-(z.val*k^2-sphericalHeightPotentialSlope j z.val)*v.1.2.1) at h
  rw [actualPendulumDependent_iff_proportional_of_momentum_ne p
    (actualAxialCovector_momentumDifferential_ne_zero q j k)]
  constructor
  · rintro ⟨a,ha⟩
    have he (v : PendulumVaryingModel) :
        sphericalAngularSpeed j z.val * v.2 +
          ((1-z.val^2)*k*v.1.2.2-(z.val*k^2-sphericalHeightPotentialSlope j z.val)*v.1.2.1) =
          a*v.2 := by
      rw [← (h.2 v).2,ha]
      change a * actualPendulumMomentumDifferential p (L v) = a*v.2
      rw [(h.2 v).1]
    have hk := he ((0,(0,1)),0)
    change sphericalAngularSpeed j z.val * 0+((1-z.val^2)*k*1-
      (z.val*k^2-sphericalHeightPotentialSlope j z.val)*0) = a*0 at hk
    have h0 : k=0 := (mul_eq_zero.mp (by linarith : (1-z.val^2)*k=0)).resolve_left
      (axialRadicand_positive z).ne'
    have hZ := he ((0,(1,0)),0)
    change sphericalAngularSpeed j z.val * 0+((1-z.val^2)*k*0-
      (z.val*k^2-sphericalHeightPotentialSlope j z.val)*1) = a*0 at hZ
    rw [h0] at hZ
    exact ⟨h0,by linarith⟩
  · rintro ⟨hk,hz⟩
    refine ⟨sphericalAngularSpeed j z.val,?_⟩
    apply ContinuousLinearMap.ext
    intro v
    obtain ⟨w,rfl⟩ := h.1.2 v
    change actualPendulumEnergyDifferential p (L w) =
      sphericalAngularSpeed j z.val * actualPendulumMomentumDifferential p (L w)
    rw [(h.2 w).1,(h.2 w).2,hk,hz]
    ring

#print axioms actualPendulumDifferentials_independent_iff
#print axioms actualAxialCovector_neg
#print axioms actualAxialCovector_exhausts
#print axioms actualAxialCovector_native_differentials
#print axioms actualAxialCovector_dependence_iff
end CannasHarness.Smooth.Ch24HW18
