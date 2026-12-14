import CannasHarness.Chapter17ActualKodairaThurstonTrueDeckGroup
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Independent checks on the literal original covering projection and on
the genuine group of homeomorphisms preserving it. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Topology
open scoped commutatorElement
open CannasHarness.Ch17ActualKodairaThurston

namespace CannasRAW.Ch17ActualKodairaThurstonDeckClassification

/-- This does not assume the covering-preserving map is a homeomorphism. -/
theorem raw_continuous_covering_map_fixed_at_actual_origin (f : Phase → Phase) (hf : Continuous f)
    (h : ktProjection ∘ f = ktProjection) (h0 : f 0 = 0) : f = id :=
  ktContinuousProjectionPreserving_eq_of_point f id hf continuous_id
    (congrFun h) (fun _ => rfl) 0 h0

def rawProbe : Phase := ![0,2,-1,3]
def rawProbeImage : Phase := ![0,5,0,3]

theorem raw_fourth_letter_in_actual_deck_group :
    let D := ktActualDeckGroupEquiv (printedLetter (3 : Fin 4))
    D.val rawProbe = rawProbeImage ∧
      D.val.symm rawProbeImage = rawProbe ∧
      ktProjection rawProbeImage = ktProjection rawProbe ∧
      ktActualDeckGroupEquiv.symm D = printedLetter (3 : Fin 4) := by
  let D := ktActualDeckGroupEquiv (printedLetter (3 : Fin 4))
  have hv : D.val rawProbe = rawProbeImage := by
    change affineDeck ⟨0,0,0,1⟩ rawProbe = rawProbeImage
    funext i
    fin_cases i
    · change (0 : ℝ) + ((0 : ℤ) : ℝ) = 0
      norm_num
    · change (2 : ℝ) + ((0 : ℤ) : ℝ) + ((1 : ℤ) : ℝ)*3 = 5
      norm_num
    · change (-1 : ℝ) + ((1 : ℤ) : ℝ) = 0
      norm_num
    · change (3 : ℝ) + ((0 : ℤ) : ℝ) = 3
      norm_num
  have hinv : D.val.symm rawProbeImage = rawProbe := by rw [← hv,D.val.symm_apply_apply]
  exact ⟨hv,hinv,hv ▸ D.property rawProbe,ktActualDeckGroupEquiv.symm_apply_apply _⟩

theorem raw_actual_fiber_point_has_unique_covering_homeomorphism (x y : Phase)
    (h : ktProjection y = ktProjection x) :
    ∃! D : Phase ≃ₜ Phase, (ktProjection ∘ D = ktProjection) ∧ D x = y := by
  obtain ⟨D,hD⟩ := (ktActualDeckEvaluate_bijective x).2 ⟨y,h⟩
  have hDx : D.val x = y := congrArg Subtype.val hD
  refine ⟨D.val,⟨(ktActualDeckGroup_mem_iff D.val).1 D.property,hDx⟩,?_⟩
  rintro E ⟨hE,hEx⟩
  let G : ktActualDeckGroup := ⟨E,(ktActualDeckGroup_mem_iff E).2 hE⟩
  have hg : ktActualDeckEvaluate x G = ktActualDeckEvaluate x D := Subtype.ext (hEx.trans hDx.symm)
  exact congrArg Subtype.val ((ktActualDeckEvaluate_bijective x).1 hg)

theorem raw_signed_commutator_in_homeomorphism_deck_group :
    ⁅ktActualDeckGroupEquiv (printedLetter (3 : Fin 4)),
       ktActualDeckGroupEquiv (printedLetter (1 : Fin 4))⁆ =
      ktActualDeckGroupEquiv (printedLetter (0 : Fin 4)) := by
  rw [← map_commutatorElement,printed_commutator_positive]

#print axioms raw_continuous_covering_map_fixed_at_actual_origin
#print axioms raw_fourth_letter_in_actual_deck_group
#print axioms raw_actual_fiber_point_has_unique_covering_homeomorphism
#print axioms raw_signed_commutator_in_homeomorphism_deck_group

end CannasRAW.Ch17ActualKodairaThurstonDeckClassification
