import CannasHarness.Chapter24ActualWeightedQuotientTopology

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 255000

noncomputable section
open Set Topology

namespace CannasHarness.RawChapter24ActualWeightedQuotientTopology

open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24ActualWeightedQuotientTopology

/-- The original two quotient topologies, with their original open
maps, satisfy the two native separation/countability conditions. -/
theorem raw_actual_weighted_original_quotients_t2_second_countable
    {n : ℕ} (w : Fin n → ℕ) (hw : ∀ k, 0 < w k) (ξ : ℝ) (hξ : ξ < 0) :
    T2Space (ComplexProjectiveQuotient w) ∧ SecondCountableTopology (ComplexProjectiveQuotient w) ∧
    T2Space (CircleReducedQuotient w ξ) ∧ SecondCountableTopology (CircleReducedQuotient w ξ) ∧
    IsOpenQuotientMap (complexQuotientMk w) ∧ IsOpenQuotientMap (circleQuotientMk w ξ) :=
  ⟨actualWeightedProjectiveQuotient_t2Space w hw ξ hξ,
    actualWeightedProjectiveQuotient_secondCountable w,
    actualWeightedCircleReduced_t2Space w ξ,actualWeightedCircleReduced_secondCountable w ξ,
    actualWeightedProjectiveQuotient_open w,actualWeightedCircleQuotient_open w ξ⟩

/-- Explicit non-effective instance: the genuine nontrivial half-turn
fixes the whole source although both quotient spaces retain the same
Hausdorff and second countable topologies. -/
theorem raw_actual_weighted_ineffective_two_quotients (n : ℕ) (ξ : ℝ) (hξ : ξ < 0) :
    let w : Fin n → ℕ := fun _ => 2
    T2Space (ComplexProjectiveQuotient w) ∧ SecondCountableTopology (ComplexProjectiveQuotient w) ∧
    T2Space (CircleReducedQuotient w ξ) ∧ SecondCountableTopology (CircleReducedQuotient w ξ) ∧
      ∃ g : RadianGroup, g ≠ 1 ∧ ∀ z : WeightedLevel w ξ,
        (circleLevelAction w ξ).toSMul.smul g z = z :=
  ⟨actualWeightedProjectiveQuotient_t2Space _ (fun _ => by decide) ξ hξ,
    actualWeightedProjectiveQuotient_secondCountable _,
    actualWeightedCircleReduced_t2Space _ ξ,actualWeightedCircleReduced_secondCountable _ ξ,
    actualWeightedAllTwo_ineffective n ξ⟩

#print axioms raw_actual_weighted_original_quotients_t2_second_countable
#print axioms raw_actual_weighted_ineffective_two_quotients

end CannasHarness.RawChapter24ActualWeightedQuotientTopology
