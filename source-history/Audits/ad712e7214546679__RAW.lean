import CannasHarness.Chapter05OriginalTwistPeriodicDiskChain

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology MeasureTheory
namespace CannasHarness.Ch05PeriodicDiskChainRawGate
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics
  Ch05CanonicalClosedAnnulusIntersection Ch05ActualPeriodicFreeDiskChain
  Ch05ProjectedRecurrenceFreeDiskChain Ch05OriginalTwistPeriodicDiskChain

theorem RAW_same_disk_actual_periodic_chain {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {U : Set ClosedStrip}
    (hpos : IsLiftedReturningDisk F 1 U) (hneg : IsLiftedReturningDisk F (-1) U) :
    Nonempty (PeriodicNativeFreeDiskChain F) :=
  same_disk_both_signs_periodic_chain hpos hneg

/-- In the original at-most-one reduction the genuine chain exists with
all explicit disk, intersection and positive-time obligations. No index
conclusion or numerical winding representation is supplied. -/
theorem RAW_original_twist_has_actual_chain
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (he : PreservesBoundaryLevels e)
    (hμ : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    (ht : ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
            (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
          ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
            (∀ x, (F.toFun (x, topRadius)).1 < x)))
    (z : ClosedAnnulus) (hu : ∀ p, e p = p → p = z) :
    ∃ (N : ℕ) (D : ℕ → Set ClosedStrip), 0 < N ∧ D N = D 0 ∧
      (∀ i ≤ N, IsOpen (D i) ∧ D i ⊆ stripInterior ∧
        Nonempty (D i ≃ₜ (ℝ × ℝ)) ∧ Disjoint (F.toFun '' D i) (D i)) ∧
      (∀ i ≤ N, ∀ j ≤ N, D i = D j ∨ Disjoint (D i) (D j)) ∧
      ∀ i < N, ∃ n : ℕ, 0 < n ∧ ((F.toFun^[n] '' D i) ∩ D (i + 1)).Nonempty := by
  obtain ⟨K⟩ := original_twist_at_most_one_fix_gives_periodic_disk_chain e F he hμ ht z hu
  exact ⟨K.length, K.disks, K.length_pos, K.closes,
    fun i hi => ⟨(K.good i hi).open_carrier, (K.good i hi).interior,
      (K.good i hi).disk, (K.good i hi).free⟩, K.disjoint_or_same, K.hop⟩

theorem RAW_actual_original_lift_isolated_fixed {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (z : ClosedAnnulus) (hu : ∀ p, e p = p → p = z) {p : ClosedStrip}
    (hp : F.toFun p = p) :
    ∃ W : Set ClosedStrip, IsOpen W ∧ p ∈ W ∧
      ∀ q ∈ W, F.toFun q = q → q = p :=
  fixed_points_of_actual_lift_are_isolated_of_at_most_one F z hu hp

#print axioms RAW_same_disk_actual_periodic_chain
#print axioms RAW_original_twist_has_actual_chain
#print axioms RAW_actual_original_lift_isolated_fixed
end CannasHarness.Ch05PeriodicDiskChainRawGate
