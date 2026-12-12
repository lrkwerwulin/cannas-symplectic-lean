import CannasHarness.Chapter05OriginalPerturbedPlaneDynamics
import Mathlib.Analysis.Normed.Module.Connected

/-! Under the original at-most-one projected fixed point hypothesis the
literal plane lift has a closed countable fixed set, contained in one
actual deck orbit. Even deleting an arbitrary extra point leaves an
open path-connected set in the actual plane. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05CountableActualPlaneFixedSet
open Set Function MeasureTheory
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05LiteralStripPlaneExtension Ch05OriginalPerturbedPlaneDynamics

def planeFixedSet (h : Plane → Plane) : Set Plane := {x | h x = x}

theorem planeFixedSet_closed {h : Plane → Plane} (hc : Continuous h) :
    IsClosed (planeFixedSet h) := isClosed_eq hc continuous_id

private theorem no_boundary_fix_of_opposite_twist {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (ht : ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
            (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
          ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
            (∀ x, (F.toFun (x, topRadius)).1 < x))) :
    ∀ p, p.2 = bottomRadius ∨ p.2 = topRadius → F.toFun p ≠ p := by
  rintro ⟨x, r⟩ (h | h) hf
  · change r = bottomRadius at h
    subst r
    have heq := congrArg (fun p : ClosedStrip => p.1) hf
    exact ht.elim (fun ht' => (ne_of_lt (ht'.1 x)) heq) (fun ht' => (ne_of_gt (ht'.1 x)) heq)
  · change r = topRadius at h
    subst r
    have heq := congrArg (fun p : ClosedStrip => p.1) hf
    exact ht.elim (fun ht' => (ne_of_gt (ht'.2 x)) heq) (fun ht' => (ne_of_lt (ht'.2 x)) heq)

private theorem projected_fixed_of_actual_lift_fixed
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e) {p : ClosedStrip} (hp : F.toFun p = p) :
    e (annulusCover p) = annulusCover p := (F.projects p).symm.trans (congrArg annulusCover hp)

theorem actual_plane_fixedSet_countable {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (he : PreservesBoundaryLevels e)
    (hn : ∀ p, p.2 = bottomRadius ∨ p.2 = topRadius → F.toFun p ≠ p)
    (z : ClosedAnnulus) (huniq : ∀ p, e p = p → p = z) :
    (planeFixedSet (planeExtend F.toFun)).Countable := by
  classical
  by_cases hex : (planeFixedSet (planeExtend F.toFun)).Nonempty
  · obtain ⟨x, hx⟩ := hex
    obtain ⟨p, _, _, hp⟩ := actual_plane_fixed_witness_in_strip F he hn hx
    let d : ℤ → Plane := fun k => intoPlane (stripDeck k p)
    apply (Set.countable_range d).mono
    intro y hy
    obtain ⟨q, _, hq, hqf⟩ := actual_plane_fixed_witness_in_strip F he hn hy
    have hqp : annulusCover q = annulusCover p :=
      (huniq _ (projected_fixed_of_actual_lift_fixed F hqf)).trans
        (huniq _ (projected_fixed_of_actual_lift_fixed F hp)).symm
    obtain ⟨k, hk⟩ := (annulusCover_eq_iff_deck q p).mp hqp
    exact ⟨k, (congrArg intoPlane hk).symm.trans hq⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hex]
    exact Set.countable_empty

theorem plane_countable_compl_pathConnected {S : Set Plane} (hS : S.Countable) :
    IsPathConnected Sᶜ := by
  apply hS.isPathConnected_compl_of_one_lt_rank
  change 1 < Module.rank ℝ (ℝ × ℝ)
  rw [rank_prod', Module.rank_self]
  norm_num

theorem actual_opposite_twist_fixedSet_and_extra_point_closed_countable
    {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e) (he : PreservesBoundaryLevels e)
    (ht : ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
            (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
          ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
            (∀ x, (F.toFun (x, topRadius)).1 < x)))
    (z : ClosedAnnulus) (huniq : ∀ p, e p = p → p = z) (m : Plane) :
    IsClosed (planeFixedSet (planeExtend F.toFun) ∪ {m}) ∧
    (planeFixedSet (planeExtend F.toFun) ∪ {m}).Countable ∧
    IsPathConnected (planeFixedSet (planeExtend F.toFun) ∪ {m})ᶜ := by
  have hcount := (actual_plane_fixedSet_countable F he (no_boundary_fix_of_opposite_twist F ht) z huniq).union
    (Set.countable_singleton m)
  exact ⟨(planeFixedSet_closed (continuous_planeExtend F.continuous_toFun)).union isClosed_singleton,
    hcount, plane_countable_compl_pathConnected hcount⟩

#print axioms actual_plane_fixedSet_countable
#print axioms plane_countable_compl_pathConnected
#print axioms actual_opposite_twist_fixedSet_and_extra_point_closed_countable
end CannasHarness.Ch05CountableActualPlaneFixedSet
