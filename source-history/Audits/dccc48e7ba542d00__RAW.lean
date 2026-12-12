import CannasHarness.Chapter05OriginalTwistActualPerturbedOrbit

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function MeasureTheory Topology unitInterval
open CannasHarness.Ch05AnnulusGraphTopology
  CannasHarness.Ch05OppositeTwistLiftCrossing CannasHarness.Ch05NativeStripDisk
  CannasHarness.Ch05ActualOpenAnnulusDynamics CannasHarness.Ch05CanonicalClosedAnnulusIntersection
  CannasHarness.Ch05ActualReturningDisks
  CannasHarness.Ch05OriginalTwistPeriodicDiskChain CannasHarness.Ch05OriginalTwistActualPerturbedOrbit

namespace CannasHarness.Ch05PeriodicPerturbationRAW

theorem original_twist_fixes_exactly_old_fixed_set_during_orbit_realization
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (hboundary : PreservesBoundaryLevels e)
    (harea : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    (htwist : ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
                (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
              ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
                (∀ x, (F.toFun (x, topRadius)).1 < x)))
    (z : ClosedAnnulus) (huniq : ∀ p, e p = p → p = z) :
    ∃ (K : Set ClosedStrip) (H : ℝ → ClosedStrip ≃ₜ ClosedStrip) (p : ClosedStrip) (n : ℕ),
      IsCompact K ∧ K ⊆ stripInterior ∧
      (Continuous (fun v : ℝ × ClosedStrip => H v.1 v.2)) ∧
      (Continuous (fun v : ℝ × ClosedStrip => (H v.1).symm v.2)) ∧
      (∀ y, H 0 y = F.toFun y) ∧ (∀ t y, F.toFun y ∉ K → H t y = F.toFun y) ∧
      (∀ t y, H t y = y ↔ F.toFun y = y) ∧
      1 < n ∧ (H 1 : ClosedStrip → ClosedStrip)^[n] p = p ∧ H 1 p ≠ p :=
  (original_twist_at_most_one_fix_gives_periodic_disk_chain e F hboundary harea htwist z huniq).elim
    (actual_chain_realizes_interior_perturbed_periodic_orbit e F)

theorem literal_displacement_loop_remains_closed_while_perturbing
    (F : ClosedStrip → ClosedStrip) (H : ℝ → ClosedStrip ≃ₜ ClosedStrip)
    (hH : Continuous (fun v : ℝ × ClosedStrip => H v.1 v.2))
    (hfix : ∀ t y, H t y = y ↔ F y = y) (γ : C(I, ClosedStrip))
    (hloop : γ 0 = γ 1) (hne : ∀ s, F (γ s) ≠ γ s) :
    ∃ D : C(I × I, {v : ℝ × ℝ // v ≠ 0}),
      (∀ t s, (D (t, s)).1 = stripCoordinates (H t (γ s)) - stripCoordinates (γ s)) ∧
      (∀ t, D (t, 0) = D (t, 1)) :=
  fixed_set_preserving_strip_isotopy_displacement_loops F H hH hfix γ hloop hne

#print axioms original_twist_fixes_exactly_old_fixed_set_during_orbit_realization
#print axioms literal_displacement_loop_remains_closed_while_perturbing
end CannasHarness.Ch05PeriodicPerturbationRAW
