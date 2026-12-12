import CannasHarness.Chapter28ActualEuclideanCornerSymplecticLift
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 15000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff BigOperators
namespace ActualMarkedComplexTransitionRawAudit
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter28ActualRegularBookShearTransfer
open CannasHarness.Chapter28RelativeCornerPhaseAngle
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28LiteralEuclideanTransitionPhase
open CannasHarness.Chapter28ActualEuclideanCornerSymplecticLift
open CannasHarness.Chapter28FiniteComplexRealSlice

section Core
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "V" => (ι→ℝ)
local notation "C" => (ι→ℂ)
local notation "P" => (V×V)

example (a : C) (p v w : P) (hA : ∀i,‖a i‖=1) (hP : ∀i,0<p.2 i) :
    complexEuclideanSymplecticTensor (fderiv ℝ (finiteBookPolar a) p v)
      (fderiv ℝ (finiteBookPolar a) p w)=(-Real.pi)*cornerCanonicalTensor v w := by
  rw [(finiteBookPolar_hasFDerivAt a p hP).fderiv]
  exact finiteBookPolar_actual_pullback a p v w hA hP

example (r : ℝ) (hr : 0<r) (p : P) (hp : p.2∈finiteHalfMomentCorner (r^2)) :
    finiteBookPolar (fun _↦(1:ℂ)) p∈actualComplexPolydisk r ∧
    (fun i ↦ ‖finiteBookPolar (fun _↦(1:ℂ)) p i‖^2)=p.2 :=
  actualBookPolar_point_and_radii r hr p hp

variable (F : (ι→ℂ)→(ι→ℂ)) (r : ℝ) (hr : 0<r)
  (hF : ContDiffOn ℝ ∞ F (actualComplexPolydisk r))
  (hN : ∀z∈actualComplexPolydisk r,∀i : ι,‖F z i‖=‖z i‖)
  (hEq : ∀z∈actualComplexPolydisk r,∀t : ι→Circle,F (finiteCircleRotate t z)=finiteCircleRotate t (F z))
  (hSym : ∀z∈actualComplexPolydisk r,∀v w : ι→ℂ,
    complexEuclideanSymplecticTensor (fderiv ℝ F z v) (fderiv ℝ F z w)=
      complexEuclideanSymplecticTensor v w)
local notation "D" => finiteHalfMomentCorner (ι:=ι) (r^2)
local notation "A" => euclideanTransitionPhase F

example (c : V) (hc : c∈D) :
    ∃ e : ℝ,0<e ∧
      ContDiffOn ℝ ∞ (cornerPeriodOneLift A c) (Metric.ball c e∩D) ∧
      cornerPeriodOneLift A c c=0 ∧
      (∀q∈Metric.ball c e∩D,∀u v : V,
        cornerDot v (fderivWithin ℝ (cornerPeriodOneLift A c) (Metric.ball c e∩D) q u)=
          cornerDot u (fderivWithin ℝ (cornerPeriodOneLift A c) (Metric.ball c e∩D) q v)) ∧
      ∀p : P,p.2∈Metric.ball c e∩D→
        F (finiteBookPolar (fun _↦(1:ℂ)) p)=finiteBookPolar (A c)
          (actualBookAngleShear (cornerPeriodOneLift A c) p) :=
  actualEuclideanCornerSymplecticLift_exists F r hr hF hN hEq hSym c hc

example (z : C) (hz : z∈actualComplexPolydisk r) (i : ι) :
    F z i=euclideanTransitionPhase F (fun i↦‖z i‖^2) i*z i :=
  euclideanTransitionPhase_reconstruct F r hr hF hN hEq z hz i
end Core

private abbrev V₂ := Fin 2→ℝ
private abbrev C₂ := Fin 2→ℂ
private def e0 : V₂ := Pi.single 0 1
private def positivePolarBase : V₂×V₂ := (0,fun _↦1)

/-- A genuine coordinate pair fixes the −π sign and scale for the
actual book-normalized polar derivative of the unscaled area form. -/
theorem literal_negative_pi_angle_moment_pair :
    complexEuclideanSymplecticTensor
      (fderiv ℝ (finiteBookPolar (fun _ : Fin 2 ↦ (1:ℂ))) positivePolarBase (e0,0))
      (fderiv ℝ (finiteBookPolar (fun _ : Fin 2 ↦ (1:ℂ))) positivePolarBase (0,e0))=-Real.pi := by
  have hp (i : Fin 2) : 0<positivePolarBase.2 i := zero_lt_one
  rw [(finiteBookPolar_hasFDerivAt (fun _ ↦ (1:ℂ)) positivePolarBase hp).fderiv,
    finiteBookPolar_actual_pullback _ _ _ _ (fun _↦norm_one) hp]
  simp [cornerCanonicalTensor,cornerDot,Fin.sum_univ_two,e0]

private def actualNegativeRotation (z : C₂) : C₂ := -z

/-- A genuine original raw symplectic transition has the lift at the
joint zero corner; no supplied regular angle-shear identity is used. -/
theorem genuine_negative_rotation_lift_at_corner :
    ∃ e : ℝ,0<e ∧
      ContDiffOn ℝ ∞ (cornerPeriodOneLift (euclideanTransitionPhase actualNegativeRotation) (0:V₂))
        (Metric.ball (0:V₂) e∩finiteHalfMomentCorner 1) ∧
      cornerPeriodOneLift (euclideanTransitionPhase actualNegativeRotation) (0:V₂) (0:V₂)=0 := by
  have hF : ContDiffOn ℝ ∞ actualNegativeRotation (actualComplexPolydisk 1) :=
    contDiff_id.neg.contDiffOn
  have hN : ∀z∈actualComplexPolydisk 1,∀i : Fin 2,‖actualNegativeRotation z i‖=‖z i‖ := by
    intro z _ i
    exact norm_neg _
  have hEq : ∀z∈actualComplexPolydisk 1,∀t : Fin 2→Circle,
      actualNegativeRotation (finiteCircleRotate t z)=finiteCircleRotate t (actualNegativeRotation z) := by
    intro z _ t
    funext i
    simp [actualNegativeRotation,finiteCircleRotate]
  have hSym : ∀z∈actualComplexPolydisk 1,∀v w : C₂,
    complexEuclideanSymplecticTensor (fderiv ℝ actualNegativeRotation z v)
      (fderiv ℝ actualNegativeRotation z w)=complexEuclideanSymplecticTensor v w := by
    intro z _ v w
    let L : C₂→L[ℝ]C₂ := -(ContinuousLinearMap.id ℝ C₂)
    have hL : actualNegativeRotation=⇑L := rfl
    rw [hL,ContinuousLinearMap.fderiv]
    change complexEuclideanSymplecticTensor (-v) (-w)=complexEuclideanSymplecticTensor v w
    simp [complexEuclideanSymplecticTensor,complexCoordinateArea]
  have h0 : (0:V₂)∈finiteHalfMomentCorner ((1:ℝ)^2) := by
    intro i _
    change (0:ℝ)∈Ico (0:ℝ) (1^2)
    norm_num
  obtain ⟨e,he,hτ,hc,_,_⟩ :=
    actualEuclideanCornerSymplecticLift_exists actualNegativeRotation 1 zero_lt_one hF hN hEq hSym 0 h0
  exact ⟨e,he,by simpa only [one_pow] using hτ,hc⟩
end ActualMarkedComplexTransitionRawAudit

#print axioms CannasHarness.Chapter28ActualBookPolarDerivative.bookPolarAngularFactor
#print axioms CannasHarness.Chapter28ActualBookPolarDerivative.bookPolarAngularFactor_unit
#print axioms CannasHarness.Chapter28ActualBookPolarDerivative.bookPolarAngularFactor_hasDerivAt
#print axioms CannasHarness.Chapter28ActualBookPolarDerivative.bookPolarScalar
#print axioms CannasHarness.Chapter28ActualBookPolarDerivative.bookPolarScalarDifferential
#print axioms CannasHarness.Chapter28ActualBookPolarDerivative.bookPolarScalarDifferential_apply
#print axioms CannasHarness.Chapter28ActualBookPolarDerivative.bookPolarScalar_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualBookPolarDerivative.finiteBookPolar
#print axioms CannasHarness.Chapter28ActualBookPolarDerivative.finiteBookPolarPairProjection
#print axioms CannasHarness.Chapter28ActualBookPolarDerivative.finiteBookPolarDifferential
#print axioms CannasHarness.Chapter28ActualBookPolarDerivative.finiteBookPolarDifferential_apply
#print axioms CannasHarness.Chapter28ActualBookPolarDerivative.finiteBookPolar_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualBookPolarSymplecticPullback.complexCoordinateArea
#print axioms CannasHarness.Chapter28ActualBookPolarSymplecticPullback.complexCoordinateArea_rotate
#print axioms CannasHarness.Chapter28ActualBookPolarSymplecticPullback.bookPolarScalar_norm
#print axioms CannasHarness.Chapter28ActualBookPolarSymplecticPullback.bookPolarScalar_area_pullback
#print axioms CannasHarness.Chapter28ActualBookPolarSymplecticPullback.complexEuclideanSymplecticTensor
#print axioms CannasHarness.Chapter28ActualBookPolarSymplecticPullback.finiteBookPolar_squared_norm
#print axioms CannasHarness.Chapter28ActualBookPolarSymplecticPullback.finiteBookPolar_actual_pullback
#print axioms CannasHarness.Chapter28ActualEuclideanCornerSymplecticLift.actualBookPolar_point_and_radii
#print axioms CannasHarness.Chapter28ActualEuclideanCornerSymplecticLift.actualEuclideanCornerSymplecticLift_exists
#print axioms CannasHarness.Chapter28ActualRegularBookShearTransfer.bookPolarAngularFactor_add
#print axioms CannasHarness.Chapter28ActualRegularBookShearTransfer.bookPolarScalar_add_angle
#print axioms CannasHarness.Chapter28ActualRegularBookShearTransfer.actualBookAngleShear
#print axioms CannasHarness.Chapter28ActualRegularBookShearTransfer.actualBookAngleShearCLM
#print axioms CannasHarness.Chapter28ActualRegularBookShearTransfer.actualBookAngleShearCLM_apply
#print axioms CannasHarness.Chapter28ActualRegularBookShearTransfer.actualBookAngleShear_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualRegularBookShearTransfer.finiteBookPolar_shear_conjugacy
#print axioms CannasHarness.Chapter28ActualRegularBookShearTransfer.regularBookShear_preserves_of_actual_transition
#print axioms CannasHarness.Chapter28LiteralEuclideanTransitionPhase.actualComplexPolydisk
#print axioms CannasHarness.Chapter28LiteralEuclideanTransitionPhase.actualComplexMomentRadii
#print axioms CannasHarness.Chapter28LiteralEuclideanTransitionPhase.actualComplexPolydisk_isOpen
#print axioms CannasHarness.Chapter28LiteralEuclideanTransitionPhase.euclideanTransitionPhase
#print axioms CannasHarness.Chapter28LiteralEuclideanTransitionPhase.euclideanTransitionPhase_contDiff
#print axioms CannasHarness.Chapter28LiteralEuclideanTransitionPhase.euclideanTransitionPhase_unit
#print axioms CannasHarness.Chapter28LiteralEuclideanTransitionPhase.euclideanTransitionPhase_reconstruct
#print axioms ActualMarkedComplexTransitionRawAudit.literal_negative_pi_angle_moment_pair
#print axioms ActualMarkedComplexTransitionRawAudit.genuine_negative_rotation_lift_at_corner
