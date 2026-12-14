import CannasHarness.Chapter17ActualKodairaThurstonActualIntegralWinding
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5700000

noncomputable section
open Function Topology
open scoped unitInterval commutatorElement
open CannasHarness.Ch17ActualKodairaThurston

namespace CannasKTActualWindingRAW

theorem raw_same_actual_q_all_three_circles (z : Phase) :
    ktActualPeriodMap (ktProjection z) =
      ((z 0 : KTUnitCircle),(z 3 : KTUnitCircle),(z 2 : KTUnitCircle)) := rfl

theorem raw_actual_abelianization_detected_by_any_real_winding_lift {q : ActualKTQuotient}
    (x : Phase) (hx : ktProjection x = q) (p : Path q q)
    (P : C(I,KTRealTriple))
    (hP : ∀ r, ktPeriodReduction (P r) = ktActualPeriodMap (p r)) :
    P 1 - P 0 = ktIntegralTripleCast
      (ktActualLoopAbelianization x hx (Abelianization.of (ktActualLoopClass p))).toAdd := by
  rw [ktActualLoopAbelianization_of]
  exact ktActualLoop_anyPeriodLift_displacement x hx p P hP

theorem raw_any_continuously_shifted_representatives_have_same_winding (q : ActualKTQuotient)
    (p : Path q q) (P R : C(I,KTRealTriple))
    (hP : ∀ t, ktPeriodReduction (P t) = ktActualPeriodMap (p t))
    (hR : ∀ t, ktPeriodReduction (R t) = ktActualPeriodMap (p t)) :
    P 1 - P 0 = R 1 - R 0 := by
  obtain ⟨x,hx⟩ := ktProjection_isOpenQuotientMap.surjective q
  exact (ktActualLoop_anyPeriodLift_displacement x hx p P hP).trans
    (ktActualLoop_anyPeriodLift_displacement x hx p R hR).symm

theorem raw_all_period_triples_arise_from_actual_loops (q : ActualKTQuotient) (a c d : ℤ) :
    ∃ (p : Path q q) (P : C(I,KTRealTriple)),
      (∀ r, ktPeriodReduction (P r) = ktActualPeriodMap (p r)) ∧
        P 1 - P 0 = ((a : ℝ),(c : ℝ),(d : ℝ)) :=
  ktActualWinding_realizes_every_integerTriple q (a,c,d)

/-- A true nontrivial null-period loop: the first printed generator has
nonzero x₂ monodromy but all three surviving integral periods vanish. -/
theorem raw_zero_actual_period_not_nullhomotopic (q : ActualKTQuotient)
    (hx : ktProjection (0 : Phase) = q) :
    ∃ (p : Path q q) (P : C(I,KTRealTriple)),
      (∀ r, ktPeriodReduction (P r) = ktActualPeriodMap (p r)) ∧
      P 1 - P 0 = 0 ∧ ¬ KTFixedEndpointHomotopy p (Path.refl q) q q := by
  obtain ⟨p,hp⟩ := ktBasedLoopLabel_surjective (0 : Phase) hx (printedLetter (0 : Fin 4))
  have hn : printedLetter (0 : Fin 4) ≠ 1 := by
    intro h
    have e := congrArg (fun γ : PrintedGamma => (γ • (0 : Phase)) (1 : Fin 4)) h
    change printedGenerator (0 : Fin 4) (0 : Phase) (1 : Fin 4) =
      (((1 : PrintedGamma) • (0 : Phase)) (1 : Fin 4)) at e
    rw [one_smul,printedGenerator_literal (0 : Fin 4)] at e
    change (0 : ℝ) + 1 = 0 at e
    norm_num at e
  have hz : deckReadout (printedLetter (0 : Fin 4)) = 1 := by
    rw [← printed_commutator_positive,map_commutatorElement]
    exact commutatorElement_eq_one_iff_mul_comm.mpr (mul_comm _ _)
  refine ⟨p,ktActualLoopPeriodLift (0 : Phase) hx p,
    ktActualLoopPeriodLift_projection (0 : Phase) hx p,?_,?_⟩
  · have hc : deckReadout (ktBasedLoopLabel (0 : Phase) hx p) = 1 := (congrArg deckReadout hp).trans hz
    have hRead : ktActualLoopIntegralReadout (0 : Phase) hx (ktActualLoopClass p) = 1 := hc
    calc
      _ = ktIntegralTripleCast
          (ktActualLoopIntegralReadout (0 : Phase) hx (ktActualLoopClass p)).toAdd :=
        ktActualLoopPeriodLift_displacement (0 : Phase) hx p
      _ = ktIntegralTripleCast (1 : MultiplicativeTriple).toAdd :=
        congrArg (fun a : MultiplicativeTriple => ktIntegralTripleCast a.toAdd) hRead
      _ = 0 := Prod.ext Int.cast_zero (Prod.ext Int.cast_zero Int.cast_zero)
  · intro h
    exact hn (hp.symm.trans ((ktBasedLoopLabel_eq_one_iff_null (0 : Phase) hx p).2 h))

#print axioms raw_same_actual_q_all_three_circles
#print axioms raw_actual_abelianization_detected_by_any_real_winding_lift
#print axioms raw_any_continuously_shifted_representatives_have_same_winding
#print axioms raw_all_period_triples_arise_from_actual_loops
#print axioms raw_zero_actual_period_not_nullhomotopic

end CannasKTActualWindingRAW
