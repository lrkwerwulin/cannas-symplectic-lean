import CannasHarness.Chapter05FranksOpenAnnulusInputs

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology MeasureTheory
namespace CannasHarness.Ch05ReturningDisksRawGate
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics
  Ch05CanonicalClosedAnnulusIntersection Ch05FranksOpenAnnulusInputs

theorem RAW_actual_lift_and_deck (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e) :
    (∃ H : ClosedStrip ≃ₜ ClosedStrip, (∀ p, H p = F.toFun p) ∧
      ∀ k p, H (stripDeck k p) = stripDeck k (H p)) ∧
    (∀ p : stripInterior, openAnnulusCover (originalOpenStripLift e F he p) =
      originalOpenAnnulus e he (openAnnulusCover p)) :=
  ⟨⟨actualLiftHomeomorph e F, fun _ => rfl, actual_lift_commutes_deck F⟩,
    original_open_strip_projects e F he⟩

/-- Explicit plus/minus integer signs and actual openness, disk geometry,
first-step freedom, and deck-injectivity in the original open strip.
No integrability or area assumption is used for this returning-disk step. -/
theorem RAW_literal_open_strip_signed_disk_pair (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e)
    (ht : ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
            (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
          ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
            (∀ x, (F.toFun (x, topRadius)).1 < x))) :
    ∃ U V : Set stripInterior,
      (IsOpen U ∧ Nonempty (U ≃ₜ (ℝ × ℝ)) ∧
        IsOpenEmbedding (fun p : U => openAnnulusCover p.1) ∧
        Disjoint (originalOpenStripLift e F he '' U) U ∧
        (∀ k : ℤ, k ≠ 0 → Disjoint U (openStripDeck k '' U))) ∧
      (IsOpen V ∧ Nonempty (V ≃ₜ (ℝ × ℝ)) ∧
        IsOpenEmbedding (fun p : V => openAnnulusCover p.1) ∧
        Disjoint (originalOpenStripLift e F he '' V) V ∧
        (∀ k : ℤ, k ≠ 0 → Disjoint V (openStripDeck k '' V))) ∧
      (∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ 0 < k ∧
        ((((originalOpenStripLift e F he : stripInterior → stripInterior)^[n]) '' U) ∩
          (openStripDeck k '' U)).Nonempty) ∧
      (∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ k < 0 ∧
        ((((originalOpenStripLift e F he : stripInterior → stripInterior)^[n]) '' V) ∩
          (openStripDeck k '' V)).Nonempty) := by
  obtain ⟨U, V, hU, hV⟩ := actual_either_opposite_twist_returning_disks F he ht
  let U' := interiorCarrier U
  let V' := interiorCarrier V
  have hU' := returning_disk_on_original_open_strip e F he hU
  have hV' := returning_disk_on_original_open_strip e F he hV
  obtain ⟨n, k, hn, hk, hret⟩ := hU'.returns
  obtain ⟨m, j, hm, hj, hret'⟩ := hV'.returns
  exact ⟨U', V',
    ⟨hU'.open_carrier, hU'.nativeDisk, hU'.exact_projection, hU'.free, hU'.deck_disjoint⟩,
    ⟨hV'.open_carrier, hV'.nativeDisk, hV'.exact_projection, hV'.free, hV'.deck_disjoint⟩,
    ⟨n, k, hn, by simpa using hk, hret⟩,
    ⟨m, j, hm, by simpa using hj, hret'⟩⟩

theorem RAW_nonwandering_actual_open_annulus (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (hμ : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    (he : PreservesBoundaryLevels e) {U : Set annulusInterior} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ n : ℕ, 0 < n ∧
      ((((originalOpenAnnulus e he : annulusInterior → annulusInterior)^[n]) '' U) ∩ U).Nonempty := by
  obtain ⟨p, hp, n, hn, hret⟩ := original_open_annulus_nonwandering e hμ he U hU hne
  exact ⟨n, hn, _, ⟨p, hp, rfl⟩, hret⟩

#print axioms RAW_actual_lift_and_deck
#print axioms RAW_literal_open_strip_signed_disk_pair
#print axioms RAW_nonwandering_actual_open_annulus
end CannasHarness.Ch05ReturningDisksRawGate
