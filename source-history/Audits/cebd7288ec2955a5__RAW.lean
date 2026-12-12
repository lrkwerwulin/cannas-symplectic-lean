import CannasHarness.Chapter05ActualPlaneLiftIsotopy

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function MeasureTheory Topology unitInterval
open CannasHarness.Ch05AnnulusGraphTopology CannasHarness.Ch05OppositeTwistLiftCrossing
  CannasHarness.Ch05ActualReturningDisks CannasHarness.Ch05ActualOpenAnnulusDynamics
  CannasHarness.Ch05CanonicalClosedAnnulusIntersection CannasHarness.Ch05NativeStripDisk
  CannasHarness.Ch05OriginalTwistPeriodicDiskChain CannasHarness.Ch05LiteralStripPlaneExtension
  CannasHarness.Ch05OriginalPerturbedPlaneDynamics CannasHarness.Ch05ActualPlaneLiftIsotopy
namespace CannasHarness.Ch05OriginalPlaneDynamicsRAW

theorem original_twist_plane_orbit_with_actual_identity_path
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (he : PreservesBoundaryLevels e)
    (harea : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    (htwist : ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
                (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
              ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
                (∀ x, (F.toFun (x, topRadius)).1 < x)))
    (z : ClosedAnnulus) (huniq : ∀ p, e p = p → p = z) :
    ∃ (K : Set Plane) (G : ℝ → Plane ≃ₜ Plane) (H : I → Plane ≃ₜ Plane) (x : Plane) (n : ℕ),
      IsCompact K ∧ K ⊆ intoPlane '' stripInterior ∧
      (Continuous (fun v : ℝ × Plane => G v.1 v.2)) ∧
      (Continuous (fun v : ℝ × Plane => (G v.1).symm v.2)) ∧
      (∀ y, G 0 y = planeExtend F.toFun y) ∧
      (∀ t y, planeExtend F.toFun y ∉ K → G t y = planeExtend F.toFun y) ∧
      (∀ t y, G t y = y ↔ planeExtend F.toFun y = y) ∧
      (Continuous (fun v : I × Plane => H v.1 v.2)) ∧
      (∀ y, H 0 y = y) ∧ (∀ y, H 1 y = G 1 y) ∧
      1 < n ∧ (G 1 : Plane → Plane)^[n] x = x ∧ G 1 x ≠ x := by
  obtain ⟨C⟩ := original_twist_at_most_one_fix_gives_periodic_disk_chain e F he harea htwist z huniq
  obtain ⟨K, G, x, n, hK, hKi, hG, hGi, h0, hOff, hFix, hn, hp, hne⟩ :=
    actual_chain_realizes_plane_perturbed_periodic_orbit e F he C
  obtain ⟨H, hH, hiz, hi1⟩ := actual_perturbed_plane_has_identity_path e F he G hG h0
  exact ⟨K, G, H, x, n, hK, hKi, hG, hGi, h0, hOff, hFix, hH, hiz, hi1, hn, hp, hne⟩

theorem plane_extension_has_no_exterior_fixed_points
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e) (he : PreservesBoundaryLevels e)
    (hn : ∀ p, p.2 = bottomRadius ∨ p.2 = topRadius → F.toFun p ≠ p)
    (x : Plane) (hx : planeExtend F.toFun x = x) :
    ∃ p ∈ stripInterior, intoPlane p = x ∧ F.toFun p = p :=
  actual_plane_fixed_witness_in_strip F he hn hx

#print axioms original_twist_plane_orbit_with_actual_identity_path
#print axioms plane_extension_has_no_exterior_fixed_points
end CannasHarness.Ch05OriginalPlaneDynamicsRAW
