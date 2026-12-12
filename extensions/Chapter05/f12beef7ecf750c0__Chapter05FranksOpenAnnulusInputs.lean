import CannasHarness.Chapter05ActualOpenAnnulusDynamics

/-! The constructed closed-strip disks lie in the open strip, and their
properties transfer to the exact subtype homeomorphism, quotient, deck action,
and iterates. This verifies the dynamical inputs, not the index theorem in
Franks (2006), doi:10.4007/annals.2006.164.1097. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology MeasureTheory
namespace CannasHarness.Ch05FranksOpenAnnulusInputs
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics
  Ch05CanonicalClosedAnnulusIntersection

def openStripDeck (k : ℤ) : stripInterior ≃ₜ stripInterior :=
  (stripDeck k).subtype (fun _ => Iff.rfl)

@[simp] theorem openStripDeck_val (k : ℤ) (p : stripInterior) :
    (openStripDeck k p : ClosedStrip) = stripDeck k p.1 := rfl

structure IsOpenReturningDisk (F : stripInterior ≃ₜ stripInterior)
    (s : ℤ) (U : Set stripInterior) : Prop where
  open_carrier : IsOpen U
  nativeDisk : Nonempty (U ≃ₜ (ℝ × ℝ))
  exact_projection : IsOpenEmbedding (fun p : U => openAnnulusCover p.1)
  projectedDisk : IsOpen (openAnnulusCover '' U) ∧
    Nonempty ((openAnnulusCover '' U) ≃ₜ (ℝ × ℝ))
  deck_disjoint : ∀ k : ℤ, k ≠ 0 → Disjoint U (openStripDeck k '' U)
  free : Disjoint (F '' U) U
  returns : ∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ 0 < s * k ∧
    (((F : stripInterior → stripInterior)^[n] '' U) ∩ (openStripDeck k '' U)).Nonempty

def interiorCarrier (U : Set ClosedStrip) : Set stripInterior :=
  (Subtype.val : stripInterior → ClosedStrip) ⁻¹' U

private def interiorCarrierHomeomorph {U : Set ClosedStrip} (hU : U ⊆ stripInterior) :
    interiorCarrier U ≃ₜ U where
  toFun p := ⟨p.1.1, p.2⟩
  invFun p := ⟨⟨p.1, hU p.2⟩, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

theorem project_iterate_to_original_closed_strip (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e) (n : ℕ) (p : stripInterior) :
    (((originalOpenStripLift e F he : stripInterior → stripInterior)^[n] p) : ClosedStrip) =
      F.toFun^[n] p.1 := by
  let h : Semiconj (Subtype.val : stripInterior → ClosedStrip)
      (originalOpenStripLift e F he) F.toFun := fun _ => rfl
  exact h.iterate_right n p

/-- The same disk/return, with the actual exact open-strip types. -/
theorem returning_disk_on_original_open_strip (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e) {s : ℤ} {U : Set ClosedStrip}
    (h : IsLiftedReturningDisk F s U) :
    IsOpenReturningDisk (originalOpenStripLift e F he) s (interiorCarrier U) := by
  let H := interiorCarrierHomeomorph h.interior
  have hproj : IsOpenEmbedding (fun p : interiorCarrier U => openAnnulusCover p.1) := by
    apply IsOpenEmbedding.of_comp _ isOpen_annulusInterior.isOpenEmbedding_subtypeVal
    exact h.open_projection.comp H.isOpenEmbedding
  have hdisc : Nonempty (interiorCarrier U ≃ₜ (ℝ × ℝ)) :=
    h.nativeDisk.elim fun a => ⟨H.trans a⟩
  have hprojDisc :
      IsOpen (openAnnulusCover '' interiorCarrier U) ∧
        Nonempty ((openAnnulusCover '' interiorCarrier U) ≃ₜ (ℝ × ℝ)) := by
    have hR : (range (fun p : interiorCarrier U => openAnnulusCover p.1)) =
        openAnnulusCover '' interiorCarrier U := by ext p; simp
    let G := hproj.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hR)
    exact ⟨hR ▸ hproj.isOpen_range, hdisc.elim fun a => ⟨G.symm.trans a⟩⟩
  refine ⟨h.open_carrier.preimage continuous_subtype_val, hdisc, hproj, hprojDisc,
    ?_, ?_, ?_⟩
  · intro k hk
    rw [Set.disjoint_left]
    rintro p hp ⟨q, hq, hqp⟩
    exact Set.disjoint_left.mp (h.deck_disjoint k hk) hp
      ⟨q.1, hq, congrArg (fun p' : stripInterior => p'.1) hqp⟩
  · rw [Set.disjoint_left]
    rintro p ⟨q, hq, hqp⟩ hp
    exact Set.disjoint_left.mp h.free
      ⟨q.1, hq, congrArg (fun p' : stripInterior => p'.1) hqp⟩ hp
  · obtain ⟨n, k, hn, hsk, q, ⟨p, hp, hpq⟩, ⟨z, hz, hzq⟩⟩ := h.returns
    let p' : stripInterior := ⟨p, h.interior hp⟩
    let z' : stripInterior := ⟨z, h.interior hz⟩
    let q' := (originalOpenStripLift e F he : stripInterior → stripInterior)^[n] p'
    have hq : q'.1 = q := (project_iterate_to_original_closed_strip e F he n p').trans hpq
    exact ⟨n, k, hn, hsk, q', ⟨p', hp, rfl⟩, ⟨z', hz, Subtype.ext (hzq.trans hq.symm)⟩⟩

/-- Both signs of correctly lifted, free returning disks and true
nonwandering for the actual open-annulus restriction. The assumptions are
only the original standard area, boundary invariance and opposite lift twists. -/
theorem actual_open_annulus_corrected_dynamical_inputs (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (F : ActualLift e) (he : PreservesBoundaryLevels e)
    (hμ : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    (ht : ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
            (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
          ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
            (∀ x, (F.toFun (x, topRadius)).1 < x))) :
    (∀ U : Set annulusInterior, IsOpen U → U.Nonempty →
      ∃ p ∈ U, ∃ n : ℕ, 0 < n ∧
        (originalOpenAnnulus e he : annulusInterior → annulusInterior)^[n] p ∈ U) ∧
    (∃ U V : Set stripInterior,
      IsOpenReturningDisk (originalOpenStripLift e F he) 1 U ∧
      IsOpenReturningDisk (originalOpenStripLift e F he) (-1) V) := by
  refine ⟨original_open_annulus_nonwandering e hμ he, ?_⟩
  obtain ⟨U, V, hU, hV⟩ := actual_either_opposite_twist_returning_disks F he ht
  exact ⟨interiorCarrier U, interiorCarrier V,
    returning_disk_on_original_open_strip e F he hU,
    returning_disk_on_original_open_strip e F he hV⟩

#print axioms project_iterate_to_original_closed_strip
#print axioms returning_disk_on_original_open_strip
#print axioms actual_open_annulus_corrected_dynamical_inputs
end CannasHarness.Ch05FranksOpenAnnulusInputs
