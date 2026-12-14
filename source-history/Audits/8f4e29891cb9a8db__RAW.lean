import CannasHarness.Chapter17ActualKodairaThurstonAbelianization
import CannasHarness.Chapter17ActualKodairaThurstonSymplecticAction

/-! Independent readouts for the literal Kodaira–Thurston generators,
not for a group with assumed relations. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

noncomputable section
open scoped commutatorElement

namespace RawActualKodairaThurston

open CannasHarness.Ch17ActualKodairaThurston

theorem raw_actual_signed_commutator_at_origin :
    (⁅printedLetter 3,printedLetter 1⁆ : PrintedGamma).val (0 : Phase) = ![0,1,0,0] := by
  rw [printed_commutator_positive]
  exact (printedGenerator_literal (0 : Fin 4) (0 : Phase)).trans (by
    funext j
    fin_cases j <;> norm_num)

theorem raw_original_generator_four_and_its_actual_derivative (z : Phase) :
    printedGenerator 3 z = ![z 0,z 1+z 3,z 2+1,z 3] ∧
    fderiv ℝ (fun q : Phase => printedGenerator 3 q) z ![0,0,0,1] = ![0,1,0,1] := by
  have hg (q : Phase) : printedGenerator 3 q = ![q 0,q 1+q 3,q 2+1,q 3] :=
    printedGenerator_literal (3 : Fin 4) q
  refine ⟨hg z,?_⟩
  let g : Coordinates := ⟨0,0,0,1⟩
  have hF : (fun q : Phase => printedGenerator 3 q) = affineDeck g := by
    funext q
    rw [hg]
    funext j
    fin_cases j <;> norm_num [affineDeck,g]
  rw [hF,(affineDeck_hasFDerivAt g z).fderiv,affineLinearPart_eval]
  funext j
  fin_cases j <;> norm_num [g]
  all_goals rfl

theorem raw_true_generated_group_abelianization_is_free_rank_three :
    Nonempty (Abelianization (Subgroup.closure (Set.range printedGenerator)) ≃*
      Multiplicative (ℤ × ℤ × ℤ)) ∧
    Module.finrank ℤ (Additive (Abelianization (Subgroup.closure (Set.range printedGenerator)))) = 3 :=
  ⟨⟨actual_printedGamma_abelianization⟩,actual_printedGamma_abelianization_rank_three⟩

theorem raw_all_actual_transformations_preserve_signed_pair
    (γ : PrintedGamma) (z u v : Phase) :
    let du := fderiv ℝ (fun w : Phase => γ.val w) z u
    let dv := fderiv ℝ (fun w : Phase => γ.val w) z v
    du 0*dv 2-du 2*dv 0+(du 1*dv 3-du 3*dv 1) =
      u 0*v 2-u 2*v 0+(u 1*v 3-u 3*v 1) := by
  intro du dv
  have h := original_all_gamma_preserve_printed_twoForm γ z u v
  simpa only [printedTwoForm_eval,printedPair] using h

#print axioms raw_actual_signed_commutator_at_origin
#print axioms raw_original_generator_four_and_its_actual_derivative
#print axioms raw_true_generated_group_abelianization_is_free_rank_three
#print axioms raw_all_actual_transformations_preserve_signed_pair

end RawActualKodairaThurston
