import CannasHarness.Chapter28ActualCornerGeneratingFunction
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 17000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Metric
open scoped ContDiff
namespace ActualCornerGeneratingFunctionRawAudit
open CannasHarness.Chapter28RelativeCornerSymplecticShear
open CannasHarness.Chapter28CornerNativeRadialData
open CannasHarness.Chapter28CornerRegularRadialExactness
open CannasHarness.Chapter28ActualCornerRadialPrimitive
open CannasHarness.Chapter28ActualBookPolarDerivative
open CannasHarness.Chapter28ActualBookPolarSymplecticPullback
open CannasHarness.Chapter28ActualRegularBookShearTransfer
open CannasHarness.Chapter28RelativeCornerPhaseAngle
open CannasHarness.Chapter28LiteralEuclideanTransitionPhase
open CannasHarness.Chapter28ActualCornerGeneratingFunction
open CannasHarness.Chapter28FiniteComplexRealSlice

section Exactness
variable {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "V" => (ι→ℝ)

example (τ : V→V) (S : Set V) (hS : IsOpen S) (hCv : Convex ℝ S)
    (hτ : ContDiffOn ℝ ∞ τ S) (c x : V) (hc : c∈S) (hx : x∈S)
    (hClosed : ∀p∈S,∀u v : V,
      cornerDot v (fderiv ℝ τ p u)=cornerDot u (fderiv ℝ τ p v)) :
    HasFDerivAt (cornerRadialPotential τ c) (cornerCovector (τ x)) x :=
  cornerRadialPotential_hasFDerivAt_regular τ S hS hCv hτ c x hc hx hClosed

example (τ : V→V) (D : Set V) (hD : Convex ℝ D) (hτ : ContinuousOn τ D) (c : V) (hc : c∈D) :
    ContinuousOn (cornerRadialPotential τ c) D :=
  cornerRadialPotential_continuousOn τ D hD hτ c hc

example (R e : ℝ) (hR : 0<R) (c q : V)
    (hq : q∈Metric.ball c e∩finiteHalfMomentCorner R) :
    ∃ δ : ℝ,0<δ ∧
      closure (Metric.ball q δ∩(Metric.ball c e∩finitePositiveMomentCorner R))⊆
        Metric.ball c e∩finiteHalfMomentCorner R ∧
      Metric.ball q δ∩(Metric.ball c e∩finiteHalfMomentCorner R)⊆
        closure (Metric.ball q δ∩(Metric.ball c e∩finitePositiveMomentCorner R)) :=
  actualCorner_small_regular_tube R e hR c q hq

example (v : V) (i : ι) : cornerCovector v (Pi.single i (1:ℝ))=v i :=
  cornerCovector_single v i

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
    ∃ e : ℝ,0<e ∧ ∃ a : V,a∈Metric.ball c e∩finitePositiveMomentCorner (r^2) ∧
      let φ := cornerRadialPotential (cornerPeriodOneLift A c) a
      ContDiffOn ℝ ∞ φ (Metric.ball c e∩D) ∧ φ a=0 ∧
      (∀q∈Metric.ball c e∩D,HasFDerivWithinAt φ (cornerCovector (cornerPeriodOneLift A c q))
        (Metric.ball c e∩D) q) ∧
      ∀p : V×V,p.2∈Metric.ball c e∩D→
        F (finiteBookPolar (fun _↦(1:ℂ)) p)=finiteBookPolar (A c)
          (actualBookAngleShear (cornerWithinGradient φ (Metric.ball c e∩D)) p) :=
  actualEuclideanCornerGeneratingFunction_exists F r hr hF hN hEq hSym c hc
end Exactness

private abbrev V₂ := Fin 2→ℝ
private def e0 : V₂ := Pi.single 0 1

/-- Calibrate strict physical within-gradient at the simultaneous
zero wall: an actual constant nonzero phase covector must not turn
into a spurious zero derivative at the corner. -/
theorem nonzero_true_joint_boundary_primitive :
    ∃ a : V₂,a∈Metric.ball (0:V₂) 1∩finitePositiveMomentCorner 1 ∧
      HasFDerivWithinAt (cornerRadialPotential (fun _ : V₂↦e0) a) (cornerCovector e0)
        (Metric.ball (0:V₂) 1∩finiteHalfMomentCorner 1) (0:V₂) ∧
      (cornerCovector e0) e0=1 := by
  let D := Metric.ball (0:V₂) 1∩finiteHalfMomentCorner 1
  let τ := fun _ : V₂ ↦ e0
  have hτ : ContDiffOn ℝ ∞ τ D := contDiffOn_const
  have hU : UniqueDiffOn ℝ D := by
    change UniqueDiffOn ℝ (Metric.ball (0:V₂) 1∩finiteHalfMomentCorner 1)
    rw [inter_comm]
    exact (finiteHalfMomentCorner_uniqueDiff 1 zero_lt_one).inter isOpen_ball
  have hc : (0:V₂)∈finiteHalfMomentCorner 1 := by
    intro i _
    change (0:ℝ)∈Ico (0:ℝ) 1
    norm_num
  have hH (q : V₂) (hq : q∈D) (v w : V₂) :
      cornerDot w (fderivWithin ℝ τ D q v)=cornerDot v (fderivWithin ℝ τ D q w) := by
    have h0 : HasFDerivAt τ (0:V₂→L[ℝ]V₂) q := hasFDerivAt_const e0 q
    rw [h0.hasFDerivWithinAt.fderivWithin (hU q hq)]
    simp [cornerDot]
  obtain ⟨a,ha,_,_,h⟩ := actualCornerRadialPrimitive_exists τ 0 1 1 zero_lt_one zero_lt_one hc hτ hH
  refine ⟨a,ha,h 0 ⟨mem_ball_self zero_lt_one,hc⟩,?_⟩
  change cornerCovector e0 (Pi.single (0:Fin 2) (1:ℝ))=1
  rw [cornerCovector_single]
  exact Pi.single_eq_same _ _
end ActualCornerGeneratingFunctionRawAudit

#print axioms CannasHarness.Chapter28ActualCornerGeneratingFunction.cornerWithinGradient
#print axioms CannasHarness.Chapter28ActualCornerGeneratingFunction.cornerCovector_single
#print axioms CannasHarness.Chapter28ActualCornerGeneratingFunction.actualEuclideanCornerGeneratingFunction_exists
#print axioms CannasHarness.Chapter28ActualCornerRadialPrimitive.actualCorner_small_regular_tube
#print axioms CannasHarness.Chapter28ActualCornerRadialPrimitive.actualCornerRadialPrimitive_exists
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerCovector
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerCovector_apply
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerDot_comm
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialPoint
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialPoint_mem
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialPoint_zero
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialPoint_one
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialPoint_contDiff
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialPoint_hasFDerivAt_spatial
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialPoint_hasDerivAt_time
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialIntegrand
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialPotential
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialIntegrandSpatialD
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialIntegrand_continuousOn_relative
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialPotential_continuousOn
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialIntegrand_smoothOn_tube
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialIntegrandSpatialD_continuousOn
#print axioms CannasHarness.Chapter28CornerNativeRadialData.cornerRadialIntegrand_hasFDerivAt_spatial
#print axioms CannasHarness.Chapter28CornerRegularRadialExactness.cornerRadialIntegrandSpatialD_formula
#print axioms CannasHarness.Chapter28CornerRegularRadialExactness.cornerRadialFTC_time_derivative
#print axioms CannasHarness.Chapter28CornerRegularRadialExactness.cornerRadialPotential_hasFDerivAt_regular
#print axioms CannasHarness.Chapter28RelativeCornerIntervalIntegral.continuous_compact_unitAverage
#print axioms CannasHarness.Chapter28RelativeCornerIntervalIntegral.ActualCornerUnitInterval
#print axioms CannasHarness.Chapter28RelativeCornerIntervalIntegral.actualCornerUnitIntervalMeasure
#print axioms CannasHarness.Chapter28RelativeCornerIntervalIntegral.actualCornerUnitIntervalMeasure_mass
#print axioms CannasHarness.Chapter28RelativeCornerIntervalIntegral.actualUnitInterval_integral_eq
#print axioms CannasHarness.Chapter28RelativeCornerIntervalIntegral.relativeUnitAverage_continuousOn
#print axioms CannasHarness.Chapter28RelativeCornerIntervalIntegral.relativeUnitAverage_hasFDerivAt_open
#print axioms ActualCornerGeneratingFunctionRawAudit.nonzero_true_joint_boundary_primitive
