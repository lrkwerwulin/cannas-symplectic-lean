import CannasHarness.Chapter05FirstContactTranslationArc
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
  CannasHarness.Ch05CountableActualPlaneFixedSet CannasHarness.Ch05CompactMovesInPuncturedPlane
  CannasHarness.Ch05NativeTranslationArcAtPeriodicPoint CannasHarness.Ch05FirstContactTranslationArc
namespace CannasHarness.Ch05NativeTranslationArcRAW

theorem original_twist_forces_true_translation_arc_and_first_contact
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (he : PreservesBoundaryLevels e)
    (harea : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    (htwist : ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
                (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
              ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
                (∀ x, (F.toFun (x, topRadius)).1 < x)))
    (z : ClosedAnnulus) (huniq : ∀ p, e p = p → p = z) :
    ∃ (g : Plane ≃ₜ Plane) (m p : Plane) (α : Path p (g p)),
      TranslationArcAt m p α ∧ Nonempty (FirstArcContact g α) ∧
      (∀ x, g x = x ↔ planeExtend F.toFun x = x) ∧
      (∃ J : I → Plane ≃ₜ Plane, (Continuous (fun v : I × Plane => J v.1 v.2)) ∧
        (∀ y, J 0 y = y) ∧ (∀ y, J 1 y = g y)) ∧
      ∃ n : ℕ, 1 < n ∧ (g : Plane → Plane)^[n] m = m ∧ g m ≠ m := by
  obtain ⟨C⟩ := original_twist_at_most_one_fix_gives_periodic_disk_chain e F he harea htwist z huniq
  obtain ⟨_, G, m, n, _, _, hG, _, h0, _, hfix, hn, hper, hne⟩ :=
    actual_chain_realizes_plane_perturbed_periodic_orbit e F he C
  have hcountOrig : (planeFixedSet (planeExtend F.toFun)).Countable :=
    ((actual_opposite_twist_fixedSet_and_extra_point_closed_countable F he htwist z huniq m).2.1).mono
      subset_union_left
  have hcount : (planeFixedSet (G 1)).Countable := by
    rw [show planeFixedSet (G 1) = planeFixedSet (planeExtend F.toFun) from Set.ext (hfix 1)]
    exact hcountOrig
  obtain ⟨A, hAm, hAf, p, α, harc⟩ := conjugate_has_actual_translation_arc (G 1) m hcount hne
  let g : Plane ≃ₜ Plane := (A.symm.trans (G 1)).trans A
  have hgFix (x : Plane) : g x = x ↔ (G 1) x = x := conjugate_preserving_fix_iff (G 1) A hAf x
  have hs : Semiconj A (G 1) g := by
    intro x
    change A ((G 1) x) = A ((G 1) (A.symm (A x)))
    rw [A.symm_apply_apply]
  have hp' : (g : Plane → Plane)^[n] m = m := by
    calc
      _ = (g : Plane → Plane)^[n] (A m) := by rw [hAm]
      _ = A ((G 1 : Plane → Plane)^[n] m) := (hs.iterate_right n m).symm
      _ = m := by rw [hper, hAm]
  obtain ⟨J, hJ, hJ0, hJ1⟩ := actual_perturbed_plane_has_identity_path e F he G hG h0
  let H : I → Plane ≃ₜ Plane := fun t => (A.symm.trans (J t)).trans A
  have hh : Continuous (fun v : I × Plane => H v.1 v.2) :=
    A.continuous.comp (hJ.comp (continuous_fst.prodMk (A.symm.continuous.comp continuous_snd)))
  refine ⟨g, m, p, α, harc, first_contact_from_actual_periodic_point g α harc.2.1 hn hp',
    (fun x => (hgFix x).trans (hfix 1 x)), ⟨H, hh, ?_, ?_⟩, n, hn, hp',
    (fun h => hne ((hgFix m).mp h))⟩
  · intro y
    change A (J 0 (A.symm y)) = y
    rw [hJ0, A.apply_symm_apply]
  · intro y
    change A (J 1 (A.symm y)) = A ((G 1) (A.symm y))
    rw [hJ1]

theorem genuine_two_leg_arc_has_exact_adjacent_intersection
    (f : Plane ≃ₜ Plane) (m : Plane) (hcount : (planeFixedSet f).Countable) (hm : f m ≠ m) :
    ∃ (A : Plane ≃ₜ Plane),
    let g : Plane ≃ₜ Plane := (A.symm.trans f).trans A
    ∃ (p : Plane) (α : Path p (g p)), Injective α ∧ m ∈ range α ∧
      range α ∩ (g '' range α) = ({p, g p} : Set Plane) ∩ {g p, g (g p)} := by
  obtain ⟨A, _, _, p, α, ha⟩ := conjugate_has_actual_translation_arc f m hcount hm
  exact ⟨A, p, α, ha.1, ha.2.1, ha.2.2.2.2⟩

#print axioms original_twist_forces_true_translation_arc_and_first_contact
#print axioms genuine_two_leg_arc_has_exact_adjacent_intersection
end CannasHarness.Ch05NativeTranslationArcRAW
