import CannasHarness.Chapter24ActualHW18AxisCoordinates
import CannasHarness.Chapter24ActualHW18SmoothCotangentAction

/-! Actual momentum-level orbit quotient for the original lifted circle.
The quotient topology is identified with an explicit meridian slice;
it is not an extra postulate that there is a smooth quotient. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff
open TopologicalSpace Function
namespace CannasHarness.Smooth.Ch24HW18

abbrev pendulumLevelTurn {j : ℝ} (g : Circle) (p : MomentumLevel j) : MomentumLevel j :=
  (actualMomentumLevelCircleAction j).smul g p

@[simp] theorem pendulumLevelTurn_one {j : ℝ} (p : MomentumLevel j) :
    pendulumLevelTurn 1 p = p := (actualMomentumLevelCircleAction j).one_smul p

theorem pendulumLevelTurn_mul {j : ℝ} (g h : Circle) (p : MomentumLevel j) :
    pendulumLevelTurn (g*h) p = pendulumLevelTurn g (pendulumLevelTurn h p) :=
  (actualMomentumLevelCircleAction j).mul_smul g h p

theorem pendulumLevelTurn_continuous (j : ℝ) :
    Continuous (fun p : Circle × MomentumLevel j => pendulumLevelTurn p.1 p.2) := by
  apply Continuous.subtype_mk
  exact cotangentTurn_joint_smooth.continuous.comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

def pendulumLevelBase {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) : AxialBand :=
  ⟨p.val.proj,by
    intro hz
    exact hj (p.property.symm.trans (nativeAngularMomentum_eq_zero_on_axis p.val hz))⟩

theorem pendulumLevelBase_continuous {j : ℝ} (hj : j ≠ 0) :
    Continuous (pendulumLevelBase hj) := by
  apply Continuous.subtype_mk
  exact actualPhaseProjection_smooth.continuous.comp continuous_subtype_val

def pendulumLevelAzimuth {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) : Circle :=
  (toAxialCoordinates (pendulumLevelBase hj p)).1

theorem pendulumLevelAzimuth_continuous {j : ℝ} (hj : j ≠ 0) :
    Continuous (pendulumLevelAzimuth hj) :=
  continuous_fst.comp (toAxialCoordinates_smooth.continuous.comp (pendulumLevelBase_continuous hj))

theorem pendulumLevelAzimuth_turn {j : ℝ} (hj : j ≠ 0) (g : Circle) (p : MomentumLevel j) :
    pendulumLevelAzimuth hj (pendulumLevelTurn g p) = g * pendulumLevelAzimuth hj p := by
  let q := pendulumLevelBase hj p
  have h : pendulumLevelBase hj (pendulumLevelTurn g p) =
      fromAxialCoordinates (g * (toAxialCoordinates q).1,(toAxialCoordinates q).2) := by
    apply Subtype.ext
    exact (actualAxialBandDiffeomorph_turn g q).symm
  unfold pendulumLevelAzimuth
  rw [h,axialCoordinates_right]

abbrev ActualMeridianSlice {j : ℝ} (hj : j ≠ 0) :=
  {p : MomentumLevel j // pendulumLevelAzimuth hj p = 1}

def normalizePendulumLevel {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) : ActualMeridianSlice hj :=
  ⟨pendulumLevelTurn (pendulumLevelAzimuth hj p)⁻¹ p,by rw [pendulumLevelAzimuth_turn,inv_mul_cancel]⟩

theorem normalizePendulumLevel_continuous {j : ℝ} (hj : j ≠ 0) :
    Continuous (normalizePendulumLevel hj) := by
  apply Continuous.subtype_mk
  exact (pendulumLevelTurn_continuous j).comp
    ((pendulumLevelAzimuth_continuous hj).inv.prodMk continuous_id)

theorem normalizePendulumLevel_turn {j : ℝ} (hj : j ≠ 0) (g : Circle) (p : MomentumLevel j) :
    normalizePendulumLevel hj (pendulumLevelTurn g p) = normalizePendulumLevel hj p := by
  apply Subtype.ext
  change pendulumLevelTurn (pendulumLevelAzimuth hj (pendulumLevelTurn g p))⁻¹
    (pendulumLevelTurn g p) = pendulumLevelTurn (pendulumLevelAzimuth hj p)⁻¹ p
  rw [pendulumLevelAzimuth_turn,← pendulumLevelTurn_mul, mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]

@[simp] theorem normalizePendulumLevel_section {j : ℝ} (hj : j ≠ 0) (p : ActualMeridianSlice hj) :
    normalizePendulumLevel hj p.val = p := by
  apply Subtype.ext
  change pendulumLevelTurn (pendulumLevelAzimuth hj p.val)⁻¹ p.val = p.val
  rw [p.property,inv_one,pendulumLevelTurn_one]

def actualPendulumLevelProduct {j : ℝ} (hj : j ≠ 0) :
    MomentumLevel j ≃ₜ Circle × ActualMeridianSlice hj where
  toFun p := (pendulumLevelAzimuth hj p,normalizePendulumLevel hj p)
  invFun p := pendulumLevelTurn p.1 p.2.val
  left_inv p := by
    change pendulumLevelTurn (pendulumLevelAzimuth hj p)
      (pendulumLevelTurn (pendulumLevelAzimuth hj p)⁻¹ p) = p
    rw [← pendulumLevelTurn_mul,mul_inv_cancel,pendulumLevelTurn_one]
  right_inv p := by
    apply Prod.ext
    · change pendulumLevelAzimuth hj (pendulumLevelTurn p.1 p.2.val) = p.1
      rw [pendulumLevelAzimuth_turn,p.2.property,mul_one]
    · change normalizePendulumLevel hj (pendulumLevelTurn p.1 p.2.val) = p.2
      rw [normalizePendulumLevel_turn,normalizePendulumLevel_section]
  continuous_toFun := (pendulumLevelAzimuth_continuous hj).prodMk
    (normalizePendulumLevel_continuous hj)
  continuous_invFun := (pendulumLevelTurn_continuous j).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

abbrev actualPendulumOrbitSetoid (j : ℝ) : Setoid (MomentumLevel j) :=
  @MulAction.orbitRel Circle (MomentumLevel j) _ (actualMomentumLevelCircleAction j)

abbrev ActualPendulumOrbit (j : ℝ) := Quotient (actualPendulumOrbitSetoid j)

def pendulumOrbitProjection {j : ℝ} (p : MomentumLevel j) : ActualPendulumOrbit j :=
  Quotient.mk (actualPendulumOrbitSetoid j) p

theorem pendulumOrbitProjection_continuous (j : ℝ) : Continuous (@pendulumOrbitProjection j) := by
  change Continuous (@Quotient.mk' (MomentumLevel j) (actualPendulumOrbitSetoid j))
  exact continuous_quotient_mk' 

theorem normalizePendulumLevel_orbit {j : ℝ} (hj : j ≠ 0) (a b : MomentumLevel j)
    (h : @MulAction.orbitRel Circle (MomentumLevel j) _ (actualMomentumLevelCircleAction j) a b) :
    normalizePendulumLevel hj a = normalizePendulumLevel hj b := by
  letI : MulAction Circle (MomentumLevel j) := actualMomentumLevelCircleAction j
  change a ∈ MulAction.orbit Circle b at h
  obtain ⟨g,hg⟩ := h
  change pendulumLevelTurn g b = a at hg
  rw [← hg,normalizePendulumLevel_turn]

def actualPendulumOrbitMeridian {j : ℝ} (hj : j ≠ 0) :
    ActualPendulumOrbit j ≃ₜ ActualMeridianSlice hj where
  toFun := Quotient.lift (normalizePendulumLevel hj) (normalizePendulumLevel_orbit hj)
  invFun p := pendulumOrbitProjection p.val
  left_inv := by
    intro x
    induction x using Quotient.ind with
    | _ p =>
      change Quotient.mk (actualPendulumOrbitSetoid j) (normalizePendulumLevel hj p).val =
        Quotient.mk (actualPendulumOrbitSetoid j) p
      apply Quotient.sound
      letI : MulAction Circle (MomentumLevel j) := actualMomentumLevelCircleAction j
      change (normalizePendulumLevel hj p).val ∈ MulAction.orbit Circle p
      exact ⟨(pendulumLevelAzimuth hj p)⁻¹,rfl⟩
  right_inv p := by
    change normalizePendulumLevel hj p.val = p
    exact normalizePendulumLevel_section hj p
  continuous_toFun := (normalizePendulumLevel_continuous hj).quotient_lift
    (normalizePendulumLevel_orbit hj)
  continuous_invFun := (pendulumOrbitProjection_continuous j).comp continuous_subtype_val

theorem actualPendulumOrbitMeridian_mk {j : ℝ} (hj : j ≠ 0) (p : MomentumLevel j) :
    actualPendulumOrbitMeridian hj (pendulumOrbitProjection p) = normalizePendulumLevel hj p := rfl

#print axioms actualPendulumLevelProduct
#print axioms actualPendulumOrbitMeridian
#print axioms actualPendulumOrbitMeridian_mk
end CannasHarness.Smooth.Ch24HW18
