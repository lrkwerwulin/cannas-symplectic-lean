import CannasHarness.Chapter17ActualKodairaThurstonCoverEndpointCriterion
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Independent tests of genuine lifts and relative homotopy.
The printed γ₄ produces a nontrivial endpoint in the literal real cover. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

noncomputable section
open Set Function Topology
open scoped unitInterval
open CannasHarness.Ch17ActualKodairaThurston

namespace CannasRAW.Ch17ActualKodairaThurstonLifting

def rawStart : Phase := ![0,0,0,1]
def rawEnd : Phase := ![0,1,1,1]
def rawArc (t : I) : Phase := ![0,(t : ℝ),(t : ℝ),1]
def rawLoop (t : I) : ActualKTQuotient := ktProjection (rawArc t)

theorem rawArc_continuous : Continuous rawArc := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_subtype_val
  · exact continuous_subtype_val
  · exact continuous_const

theorem rawArc_zero : rawArc 0 = rawStart := rfl
theorem rawArc_one : rawArc 1 = rawEnd := rfl

theorem rawFourthEndpoint : printedLetter (3 : Fin 4) • rawStart = rawEnd := by
  change affineDeck ⟨0,0,0,1⟩ rawStart = rawEnd
  funext i
  fin_cases i
  · change (0 : ℝ)+((0 : ℤ) : ℝ) = 0
    norm_num
  · change (0 : ℝ)+((0 : ℤ) : ℝ)+((1 : ℤ) : ℝ)*1 = 1
    norm_num
  · change (0 : ℝ)+((1 : ℤ) : ℝ) = 1
    norm_num
  · change (1 : ℝ)+((0 : ℤ) : ℝ) = 1
    norm_num

theorem rawEndpoint_ne_start : rawEnd ≠ rawStart := by
  intro h
  have e := congrFun h (2 : Fin 4)
  change (1 : ℝ) = 0 at e
  norm_num at e

theorem rawLoop_continuous : Continuous rawLoop :=
  ktProjection_isOpenQuotientMap.continuous.comp rawArc_continuous

/-- The chosen anchored lift of the actual closed projected γ₄ arc
has the actual translated endpoint, not the starting point. -/
theorem raw_actual_loop_lift_reaches_fourth_endpoint :
    let L := ktActualPathLift rawLoop rawLoop_continuous rawStart rfl
    L 1 = printedLetter (3 : Fin 4) • rawStart ∧
      L 1 ≠ rawStart ∧ rawLoop 1 = rawLoop 0 := by
  let L := ktActualPathLift rawLoop rawLoop_continuous rawStart rfl
  have hEq : (L : I → Phase) = rawArc :=
    ktCoverPathLifts_eq rawLoop L rawArc L.continuous rawArc_continuous
      (ktActualPathLift_projection rawLoop rawLoop_continuous rawStart rfl)
      (fun _ => rfl) (ktActualPathLift_zero rawLoop rawLoop_continuous rawStart rfl)
  have hend : L 1 = rawEnd := congrFun hEq 1
  have hp : ktProjection rawEnd = ktProjection rawStart :=
    rawFourthEndpoint ▸ ktProjection_smul (printedLetter (3 : Fin 4)) rawStart
  exact ⟨hend.trans rawFourthEndpoint.symm,(fun h => rawEndpoint_ne_start (hend.symm.trans h)),hp⟩

/-- A genuine nontrivial loop witness, expressed as the nonexistence of
a literal fixed-endpoint continuous square. This is not a group comparison. -/
theorem raw_actual_fourth_loop_not_null_relative_endpoints :
    ¬ KTFixedEndpointHomotopy rawLoop (fun _ => ktProjection rawStart)
      (ktProjection rawStart) (ktProjection rawStart) := by
  intro h
  have hp : ktProjection rawEnd = ktProjection rawStart :=
    rawFourthEndpoint ▸ ktProjection_smul (printedLetter (3 : Fin 4)) rawStart
  have hrel : KTFixedEndpointHomotopy rawLoop (fun _ => ktProjection rawStart)
      (ktProjection (rawArc 0)) (ktProjection (rawArc 1)) := by
    rw [rawArc_zero,rawArc_one,hp]
    exact h
  have he := (ktActualFixedEndpointHomotopy_iff rawLoop (fun _ => ktProjection rawStart)
    rawArc (fun _ => rawStart) rawArc_continuous continuous_const
    (fun _ => rfl) (fun _ => rfl) rawArc_zero).1 hrel
  exact rawEndpoint_ne_start (rawArc_one.symm.trans he)

def rawMovingLift (v : I×I) : Phase := ![(v.1 : ℝ),(v.2 : ℝ),(v.2 : ℝ),1]

theorem rawMovingLift_continuous : Continuous rawMovingLift := by
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtype_val.comp continuous_fst
  · exact continuous_subtype_val.comp continuous_snd
  · exact continuous_subtype_val.comp continuous_snd
  · exact continuous_const

/-- The jointly continuous lift correctly handles an entire nonconstant
initial edge, not just a fixed starting point at a single parameter. -/
theorem raw_actual_moving_edge_homotopy_lift :
    let p := ktProjection ∘ rawMovingLift
    ∃ F : I×I → Phase, Continuous F ∧
      (∀ a : I, F (a,0) = ![(a : ℝ),0,0,1]) ∧
      (∀ a t : I, ktProjection (F (a,t)) = p (a,t)) ∧
      ∀ a : I, F (a,1) = ![(a : ℝ),1,1,1] := by
  let p := ktProjection ∘ rawMovingLift
  let start (a : I) := rawMovingLift (a,0)
  have hp : Continuous p := ktProjection_isOpenQuotientMap.continuous.comp rawMovingLift_continuous
  have hs : Continuous start := rawMovingLift_continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨F,⟨hF,hF₀,hFp⟩,hUniq⟩ := ktActualHomotopyLift_existsUnique p hp start hs (fun _ => rfl)
  have he : rawMovingLift = F := hUniq _ ⟨rawMovingLift_continuous,fun _ => rfl,fun _ _ => rfl⟩
  exact ⟨F,hF,hF₀,hFp,fun a => (congrFun he (a,1)).symm⟩

#print axioms raw_actual_loop_lift_reaches_fourth_endpoint
#print axioms raw_actual_fourth_loop_not_null_relative_endpoints
#print axioms raw_actual_moving_edge_homotopy_lift

end CannasRAW.Ch17ActualKodairaThurstonLifting
