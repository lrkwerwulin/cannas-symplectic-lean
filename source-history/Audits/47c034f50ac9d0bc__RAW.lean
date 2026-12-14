import CannasHarness.Chapter17ActualKodairaThurstonChartwiseHOne
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 5500000

noncomputable section
open Function
open scoped ContDiff Manifold unitInterval
open CannasHarness.Ch17ActualKodairaThurston

namespace CannasKTActualChartwiseHOneRAW

theorem raw_same_closed_exact_quotient_three_real_dimensions :
    Module.Finite ℝ (Quotient ktActualChartwiseHOneRel) ∧
      Module.finrank ℝ (Quotient ktActualChartwiseHOneRel) = 3 :=
  ⟨ktActualChartwiseHOne_moduleFinite,ktActualChartwiseHOne_finrank⟩

theorem raw_actual_quotient_relation_is_one_global_smooth_primitive
    (α β : KTClosedChartwiseOneForm) :
    (ktActualChartwiseHOneMk α : Quotient ktActualChartwiseHOneRel) =
        ktActualChartwiseHOneMk β ↔
      ∃ f : ActualKTQuotient → ℝ, ContMDiff KTRealAtlasModel KTRealScalarModel ∞ f ∧
        ∀ (x : Phase) (w : KTComplex), w ∈ (ktComplexChart x).target →
          DifferentiableAt ℝ (f ∘ (ktComplexChart x).symm) w ∧
          fderiv ℝ (f ∘ (ktComplexChart x).symm) w =
            ktActualChartFormCoefficients (fun q => α.1 q - β.1 q) x w :=
  ktActualChartwiseHOne_class_eq_iff α β

theorem raw_actual_differentials_have_zero_quotient_class (f : KTChartwiseSmoothFunction) :
    (ktActualChartwiseHOneMk (ktActualChartwiseExteriorDerivativeZero f) :
      Quotient ktActualChartwiseHOneRel) = 0 :=
  (ktActualChartwiseHOne_mk_eq_zero_iff _).2 ⟨f,rfl⟩

/-- Three signed periods on the author's geometric generators; the
central fourth actual period is zero. -/
theorem raw_named_gamma_periods_are_two_minus_three_five_and_central_zero :
    let u := (ktActualChartwiseHOneMk (ktClosedCoordinateOneForm (2,-3,5)) : KTActualChartwiseHOne)
    let c := ktActualChartwiseHOnePeriodEquiv u
    c.1 (printedLetter (2 : Fin 4)) = 2 ∧
      c.1 (printedLetter (1 : Fin 4)) = -3 ∧
      c.1 (printedLetter (3 : Fin 4)) = 5 ∧
      c.1 (printedLetter (0 : Fin 4)) = 0 := by
  intro u c
  have hc : c = ktDeckCharacterFromWeights (2,-3,5) := by
    change ktActualChartwiseHOnePeriodEquiv
      (ktActualChartwiseHOneMk (ktClosedCoordinateOneForm (2,-3,5))) = _
    rw [ktActualChartwiseHOnePeriodEquiv_mk,ktClosedChartwisePeriod_coordinate]
  rw [hc]
  change ktFormPairing (2,-3,5) (ktIntegralTripleCast (deckReadout (printedLetter (2 : Fin 4))).toAdd) = 2 ∧
    ktFormPairing (2,-3,5) (ktIntegralTripleCast (deckReadout (printedLetter (1 : Fin 4))).toAdd) = -3 ∧
    ktFormPairing (2,-3,5) (ktIntegralTripleCast (deckReadout (printedLetter (3 : Fin 4))).toAdd) = 5 ∧
    ktFormPairing (2,-3,5) (ktIntegralTripleCast (deckReadout (printedLetter (0 : Fin 4))).toAdd) = 0
  rw [ktDeckReadout_on_printed_gamma3,ktDeckReadout_on_printed_gamma2,
    ktDeckReadout_on_printed_gamma4,ktDeckReadout_on_printed_gamma1]
  norm_num [ktFormPairing,ktIntegralTripleCast]

theorem raw_period_is_actual_lifted_endpoints (α : KTClosedChartwiseOneForm)
    (x : Phase) (p : Path (ktProjection x) (ktProjection x)) :
    (ktActualChartwiseHOnePeriodEquiv (ktActualChartwiseHOneMk α)).1 (ktBasedLoopLabel x rfl p) =
      ktClosedCoverRadialPrimitive α.1 (ktBasedLift x rfl p 1) -
      ktClosedCoverRadialPrimitive α.1 (ktBasedLift x rfl p 0) :=
  ktActualChartwiseHOnePeriod_on_literal_loop α x rfl p

#print axioms raw_same_closed_exact_quotient_three_real_dimensions
#print axioms raw_actual_quotient_relation_is_one_global_smooth_primitive
#print axioms raw_actual_differentials_have_zero_quotient_class
#print axioms raw_named_gamma_periods_are_two_minus_three_five_and_central_zero
#print axioms raw_period_is_actual_lifted_endpoints

end CannasKTActualChartwiseHOneRAW
