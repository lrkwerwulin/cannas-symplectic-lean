import CannasHarness.Chapter17ActualKodairaThurstonGlobalAtlasPeriodsAndExactness
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6800000

noncomputable section
open Function Topology
open scoped ContDiff Manifold unitInterval
open CannasHarness.Ch17ActualKodairaThurston

namespace CannasKTActualClosedFormRAW

theorem raw_real_exterior_derivative_in_every_actual_chart (c : KTFormWeights) (x : Phase)
    (w : KTComplex) (hw : w ∈ (ktComplexChart x).target) (u v : KTComplex) :
    fderiv ℝ (ktActualChartFormCoefficients (ktActualCoordinateForm c) x) w u v -
      fderiv ℝ (ktActualChartFormCoefficients (ktActualCoordinateForm c) x) w v u = 0 :=
  ktActualCoordinateForm_closed c x w hw u v

theorem raw_y2_actual_pullback_on_unit_vector (z : Phase) :
    let e : Phase := fun i => if i = (3 : Fin 4) then 1 else 0
    ktActualChartFormCoefficients ktActualDY2 z (ktComplexCoordinates z)
      (fderiv ℝ (ktComplexChart z ∘ ktProjection) z e) = 1 := by
  intro e
  have eqn := congrArg (fun D : Phase →L[ℝ] ℝ => D e) (ktActualCoverChartForm_pullback (0,1,0) z)
  refine eqn.trans ?_
  simp [ktRealCoordinateCovector_apply,ktFormPairing,e]

theorem raw_actual_fourth_loop_y1_form_is_one (t : ℝ) (P : C(I,KTRealTriple))
    (hP : ∀ r, ktPeriodReduction (P r) =
      ktActualPeriodMap (ktActualProjectedDeckLoop (0 : Phase) (printedLetter (3 : Fin 4)) r)) :
    let γ := printedLetter (3 : Fin 4)
    let z := ktRealDeckArc (0 : Phase) (γ • (0 : Phase)) t
    ktActualChartFormCoefficients ktActualDY1 z (ktComplexCoordinates z)
      (deriv (ktComplexChart z ∘ ktActualDeckClock (0 : Phase) γ) t) = 1 := by
  intro γ z
  have hy : (γ • (0 : Phase)) (2 : Fin 4) = 1 := by
    change printedGenerator (3 : Fin 4) (0 : Phase) (2 : Fin 4) = 1
    have h := congrFun (printedGenerator_literal (3 : Fin 4) (0 : Phase)) (2 : Fin 4)
    change printedGenerator (3 : Fin 4) (0 : Phase) (2 : Fin 4) = (0 : ℝ) + 1 at h
    simpa only [zero_add] using h
  calc
    _ = ktFormPairing (0,0,1) (P 1 - P 0) :=
      ktActualForm_on_deck_clock_in_chart (0,0,1) 0 γ t P hP
    _ = ktRealCoordinateCovector (0,0,1) (γ • (0 : Phase) - 0) :=
      (ktProjectedDeckLoop_velocity_period (0,0,1) 0 γ P hP).symm
    _ = 1 := by
      rw [sub_zero,ktRealCoordinateCovector_apply]
      simp [ktFormPairing,hy]

theorem raw_actual_y2_has_no_global_primitive :
    ¬ ∃ f : ActualKTQuotient → ℝ, KTAtlasIsPrimitive f ktActualDY2 := by
  rintro ⟨f,hf⟩
  have h := ktActualCoordinateForms_independent_mod_exact (0,1,0) f hf
  exact one_ne_zero (congrArg (fun c : KTFormWeights => c.2.1) h)

#print axioms raw_real_exterior_derivative_in_every_actual_chart
#print axioms raw_y2_actual_pullback_on_unit_vector
#print axioms raw_actual_fourth_loop_y1_form_is_one
#print axioms raw_actual_y2_has_no_global_primitive

end CannasKTActualClosedFormRAW
