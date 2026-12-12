import CannasHarness.Chapter05DeckClassBoundaryNullhomotopy
import CannasHarness.Chapter05OriginalAnnulusIdentityHomotopy

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology
namespace CannasHarness.Ch05BoundaryNullhomotopyRawGate
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics
  Ch05PuncturedPlanePathCancellation Ch05ActualBoundaryDisplacementLoop
  Ch05DeckClassBoundaryNullhomotopy Ch05OriginalAnnulusIdentityHomotopy

/-- The literal chosen-lift rectangle gives a genuine based homotopy in the
punctured plane under either strict opposite boundary twist orientation. -/
theorem RAW_original_lift_null_boundary {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (hfin : {p : ClosedAnnulus | e p = p}.Finite)
    (ht : ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
            (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
          ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
            (∀ x, (F.toFun (x, topRadius)).1 < x))) :
    ∃ a : ℝ, a ∈ Ioo 0 1 ∧
      ∃ (hbot : ∀ x, displacement F (x, bottomRadius) ≠ 0)
        (htop : ∀ x, displacement F (x, topRadius) ≠ 0)
        (hseam : ∀ r : Radius, displacement F (a, r) ≠ 0),
        (fundamentalBoundaryDisplacementLoop F a hbot htop hseam).Homotopic
          (Path.refl (displacementPoint F (a, bottomRadius) (hbot a))) :=
  finite_opposite_twist_has_null_boundary F hfin ht

/-- Given an actual projected fixed point, use its genuine deck class, not an
arbitrarily imposed lift, to apply the boundary argument. No positive index
or local index equality is assumed in this gate. -/
theorem RAW_projected_fix_actual_deck_null_boundary {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e)
    (hfin : {p : ClosedAnnulus | e p = p}.Finite) (hbf : OriginalBoundaryFixedFree e)
    (p : ClosedStrip) (hp : e (annulusCover p) = annulusCover p) :
    ∃ k : ℤ, let G := integerShiftedLift F k
      G.toFun p = p ∧
      ∃ a : ℝ, a ∈ Ioo 0 1 ∧
        ∃ (hbot : ∀ x, displacement G (x, bottomRadius) ≠ 0)
          (htop : ∀ x, displacement G (x, topRadius) ≠ 0)
          (hseam : ∀ r : Radius, displacement G (a, r) ≠ 0),
          (fundamentalBoundaryDisplacementLoop G a hbot htop hseam).Homotopic
            (Path.refl (displacementPoint G (a, bottomRadius) (hbot a))) := by
  obtain ⟨k, hk⟩ := projected_fix_is_fix_of_some_integer_shift F hp
  exact ⟨k, hk, signed_boundary_nullhomotopy_in_every_deck_class F he hfin hbf k⟩

theorem RAW_original_open_annulus_identity_homotopy
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e) (he : PreservesBoundaryLevels e) :
    (ContinuousMap.id annulusInterior).Homotopic
      (⟨originalOpenAnnulus e he, (originalOpenAnnulus e he).continuous⟩ :
        C(annulusInterior, annulusInterior)) :=
  originalOpenAnnulus_homotopic_identity e F he

#print axioms RAW_original_lift_null_boundary
#print axioms RAW_projected_fix_actual_deck_null_boundary
#print axioms RAW_original_open_annulus_identity_homotopy
end CannasHarness.Ch05BoundaryNullhomotopyRawGate
