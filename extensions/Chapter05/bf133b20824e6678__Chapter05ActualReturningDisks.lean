import CannasHarness.Chapter05BoundaryTwistOrbit
import CannasHarness.Chapter05NativeStripDisk

/-! Nonintegrable returning-disk construction for the original annulus map.
The lifted boundary iterate stays on the boundary, not in a hypothetical
invariant interior collar. A finite genuine return transfers to one point of
a free, deck-disjoint interior disk by continuity of that same iterate. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Ch05ActualReturningDisks
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing
  Ch05BoundaryTwistOrbit Ch05NativeStripDisk

def PreservesBoundaryLevels (e : ClosedAnnulus → ClosedAnnulus) : Prop :=
  (∀ p, ((e p).2 : ℝ) = -1 ↔ (p.2 : ℝ) = -1) ∧
  (∀ p, ((e p).2 : ℝ) = 1 ↔ (p.2 : ℝ) = 1)

structure IsLiftedReturningDisk {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (s : ℤ) (U : Set ClosedStrip) : Prop where
  open_carrier : IsOpen U
  interior : U ⊆ stripInterior
  nativeDisk : Nonempty (U ≃ₜ (ℝ × ℝ))
  open_projection : IsOpenEmbedding (fun p : U => annulusCover p.1)
  projectedDisk : Nonempty ((annulusCover '' U) ≃ₜ (ℝ × ℝ))
  deck_disjoint : ∀ k : ℤ, k ≠ 0 → Disjoint U (stripDeck k '' U)
  free : Disjoint (F.toFun '' U) U
  returns : ∃ n : ℕ, ∃ k : ℤ, 0 < n ∧ 0 < s * k ∧
    ((F.toFun^[n] '' U) ∩ (stripDeck k '' U)).Nonempty

theorem actual_lift_radial_projects {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (p : ClosedStrip) :
    (F.toFun p).2 = (e (annulusCover p)).2 := congrArg (fun z : ClosedAnnulus => z.2) (F.projects p)

theorem actual_lift_preserves_interior {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e) :
    MapsTo F.toFun stripInterior stripInterior := by
  intro p hp
  have hp' : (p.2 : ℝ) ∈ Ioo (-1) 1 := hp
  have hlow : (((F.toFun p).2 : Radius) : ℝ) ≠ -1 := by
    rw [actual_lift_radial_projects]
    intro h
    exact (ne_of_gt hp'.1) ((he.1 (annulusCover p)).mp h)
  have hupp : (((F.toFun p).2 : Radius) : ℝ) ≠ 1 := by
    rw [actual_lift_radial_projects]
    intro h
    exact (ne_of_lt hp'.2) ((he.2 (annulusCover p)).mp h)
  exact ⟨lt_of_le_of_ne (F.toFun p).2.property.1 hlow.symm,
    lt_of_le_of_ne (F.toFun p).2.property.2 hupp⟩

theorem actual_lift_preserves_bottom {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e) (x : ℝ) :
    (F.toFun (x, bottomRadius)).2 = bottomRadius := by
  rw [actual_lift_radial_projects]
  exact Subtype.ext ((he.1 (annulusCover (x, bottomRadius))).mpr rfl)

theorem actual_lift_preserves_top {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e) (x : ℝ) :
    (F.toFun (x, topRadius)).2 = topRadius := by
  rw [actual_lift_radial_projects]
  exact Subtype.ext ((he.2 (annulusCover (x, topRadius))).mpr rfl)

/-- Any point of the actual closed radius is in the closure of the open radius. -/
theorem mem_closure_radialInterior (b : Radius) : b ∈ closure radialInterior := by
  rw [closure_subtype]
  have hi : (Subtype.val : Radius → ℝ) '' radialInterior = Ioo (-1 : ℝ) 1 := by
    ext r
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact hq
    · intro hr
      exact ⟨⟨r, hr.1.le, hr.2.le⟩, hr, rfl⟩
  rw [hi, closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
  exact b.property

private theorem radialSlice_near (b r : Radius) (η : ℝ) :
    r ∈ radialSlice (max (-1) ((b : ℝ) - η)) (min 1 ((b : ℝ) + η)) ↔
    r ∈ radialInterior ∧ r ∈ Metric.ball b η := by
  change max (-1) ((b : ℝ) - η) < (r : ℝ) ∧ (r : ℝ) < min 1 ((b : ℝ) + η) ↔
    ((-1 : ℝ) < (r : ℝ) ∧ (r : ℝ) < 1) ∧ dist (r : ℝ) (b : ℝ) < η
  rw [max_lt_iff, lt_min_iff, Real.dist_eq, abs_lt]
  constructor
  · rintro ⟨⟨hl, hbl⟩, hu, hbu⟩
    exact ⟨⟨hl, hu⟩, by linarith, by linarith⟩
  · rintro ⟨⟨hl, hu⟩, hbl, hbu⟩
    exact ⟨⟨hl, by linarith⟩, hu, by linarith⟩

/-- Boundary strict drift alone constructs a genuine interior returning disk
of the same sign, for the same untouched lift. In particular, no return of an
orbit wholly inside a chosen collar is required. -/
theorem exists_native_lifted_returning_disk {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e) (s : ℤ)
    (hs : s = 1 ∨ s = -1) (b : Radius)
    (hb : ∀ x : ℝ, (F.toFun (x, b)).2 = b)
    (ht : ∀ x, 0 < directedDisplacement F s (x, b)) :
    ∃ U : Set ClosedStrip, IsLiftedReturningDisk F s U := by
  obtain ⟨δ, hδ, hd⟩ := exists_uniform_boundary_drift F s b ht
  let w : ℝ := min (δ / 8) (1 / 8)
  have hw : 0 < w := lt_min (by positivity) (by norm_num)
  have hwδ : 2 * w < δ := by
    have h := min_le_left (δ / 8) (1 / 8 : ℝ)
    change w ≤ δ / 8 at h
    linarith
  have hw1 : 2 * w < 1 := by
    have h := min_le_right (δ / 8) (1 / 8 : ℝ)
    change w ≤ 1 / 8 at h
    linarith
  obtain ⟨x, n, k, hn, hk, hshift, hrad⟩ :=
    exists_lift_boundary_deck_return F s hs b hb ht (ε := w) hw
  let O : Set ClosedStrip := {p | 2 * w < directedDisplacement F s p}
  have hO : IsOpen O := isOpen_lt continuous_const (continuous_directedDisplacement F s)
  have hline : Icc (x - w) (x + w) ×ˢ ({b} : Set Radius) ⊆ O := by
    intro p hp
    have hp' : p.2 = b := hp.2
    change 2 * w < directedDisplacement F s (p.1, p.2)
    rw [hp']
    exact hwδ.trans_le (hd p.1)
  obtain ⟨A, B, _, hB, hA, hBb, hAB⟩ :=
    generalized_tube_lemma isCompact_Icc isCompact_singleton hO hline
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.mp hB b (hBb (mem_singleton b))
  let l : ℝ := max (-1) ((b : ℝ) - η)
  let u : ℝ := min 1 ((b : ℝ) + η)
  have hl : -1 ≤ l := le_max_left _ _
  have hu : u ≤ 1 := min_le_left _ _
  have hlu : l < u := by
    dsimp [l, u]
    rw [max_lt_iff, lt_min_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith [b.property.1]⟩,
      by linarith [b.property.2], by linarith⟩
  let U : Set ClosedStrip := stripRectangle (x - w) (x + w) l u
  have hax : x - w < x + w := by linarith
  have hw' : (x + w) - (x - w) < 1 := by linarith
  have hU : U ⊆ O := by
    intro p hp
    have ha : p.1 ∈ A := hA ⟨hp.1.1.le, hp.1.2.le⟩
    have hbb : p.2 ∈ B := hball ((radialSlice_near b p.2 η).mp hp.2).2
    exact hAB ⟨ha, hbb⟩
  have hfree : Disjoint (F.toFun '' U) U := by
    rw [Set.disjoint_left]
    rintro q ⟨p, hp, rfl⟩ hq
    have hgap : 2 * w < (s : ℝ) * ((F.toFun p).1 - p.1) := hU hp
    have hxp : p.1 ∈ Ioo (x - w) (x + w) := hp.1
    have hxq : (F.toFun p).1 ∈ Ioo (x - w) (x + w) := hq.1
    rcases hs with rfl | rfl
    · simp at hgap
      linarith [hxp.1, hxq.2]
    · simp at hgap
      linarith [hxp.2, hxq.1]
  let G : Radius → ClosedStrip := fun r => F.toFun^[n] (x, r)
  have hG : Continuous G := (F.continuous_toFun.iterate n).comp
    (continuous_const.prodMk continuous_id)
  let W : Set Radius := Metric.ball b η ∩ (fun r => (G r).2) ⁻¹' Metric.ball b η ∩
    (fun r => (G r).1) ⁻¹' Ioo (x + (k : ℝ) - w) (x + (k : ℝ) + w)
  have hW : IsOpen W := (Metric.isOpen_ball.inter
      (Metric.isOpen_ball.preimage (continuous_snd.comp hG))).inter
    (isOpen_Ioo.preimage (continuous_fst.comp hG))
  have hbW : b ∈ W := by
    change (b ∈ Metric.ball b η ∧ (G b).2 ∈ Metric.ball b η) ∧
      (G b).1 ∈ Ioo (x + (k : ℝ) - w) (x + (k : ℝ) + w)
    refine ⟨⟨Metric.mem_ball_self hη, ?_⟩, ?_⟩
    · change (F.toFun^[n] (x, b)).2 ∈ Metric.ball b η
      rw [hrad]
      exact Metric.mem_ball_self hη
    · change (F.toFun^[n] (x, b)).1 ∈ Ioo (x + (k : ℝ) - w) (x + (k : ℝ) + w)
      have hh := abs_lt.mp hshift
      exact ⟨by linarith [hh.1], by linarith [hh.2]⟩
  obtain ⟨r, hrW, hri⟩ := mem_closure_iff.mp (mem_closure_radialInterior b) W hW hbW
  have hrW' : (r ∈ Metric.ball b η ∧ (G r).2 ∈ Metric.ball b η) ∧
      (G r).1 ∈ Ioo (x + (k : ℝ) - w) (x + (k : ℝ) + w) := hrW
  have hstart : (x, r) ∈ U :=
    ⟨⟨by linarith, by linarith⟩, (radialSlice_near b r η).mpr ⟨hri, hrW'.1.1⟩⟩
  have hfinishi : (G r).2 ∈ radialInterior :=
    (actual_lift_preserves_interior F he).iterate n (show (x, r) ∈ stripInterior from hri)
  let q : ClosedStrip := ((G r).1 - (k : ℝ), (G r).2)
  have hq : q ∈ U := by
    refine ⟨?_, (radialSlice_near b (G r).2 η).mpr ⟨hfinishi, hrW'.1.2⟩⟩
    change (G r).1 - (k : ℝ) ∈ Ioo (x - w) (x + w)
    exact ⟨by linarith [hrW'.2.1], by linarith [hrW'.2.2]⟩
  have hdeck : stripDeck k q = G r := by
    apply Prod.ext
    · simp [q]
    · rfl
  refine ⟨U, isOpen_stripRectangle _ _ _ _, stripRectangle_interior hl hu,
    ⟨stripRectangle_disk hax hlu hl hu⟩, stripRectangle_cover_openEmbedding hw',
    (stripRectangle_projected_disk hax hlu hl hu hw').2,
    fun j hj => stripRectangle_no_deck_overlap hw' hj, hfree, ?_⟩
  exact ⟨n, k, hn, hk, G r, ⟨(x, r), hstart, rfl⟩, ⟨q, hq, hdeck⟩⟩

/-- The exact two signed lifted disks required by the corrected returning-disk
hypothesis, for a general possibly coupled annulus map under the original
normalized strict opposite boundary twists. -/
theorem actual_opposite_twist_returning_disks {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e)
    (hlower : ∀ x, (F.toFun (x, bottomRadius)).1 < x)
    (hupper : ∀ x, x < (F.toFun (x, topRadius)).1) :
    ∃ U V : Set ClosedStrip, IsLiftedReturningDisk F 1 U ∧
      IsLiftedReturningDisk F (-1) V := by
  obtain ⟨U, hU⟩ := exists_native_lifted_returning_disk F he 1 (Or.inl rfl) topRadius
    (actual_lift_preserves_top F he) (fun x => by
      simpa [directedDisplacement] using sub_pos.mpr (hupper x))
  obtain ⟨V, hV⟩ := exists_native_lifted_returning_disk F he (-1) (Or.inr rfl) bottomRadius
    (actual_lift_preserves_bottom F he) (fun x => by
      simp [directedDisplacement]; linarith [hlower x])
  exact ⟨U, V, hU, hV⟩

/-- Both choices of opposite orientation in the book's actual twist
condition give the corrected two signed disks, without conjugating the map. -/
theorem actual_either_opposite_twist_returning_disks {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (he : PreservesBoundaryLevels e)
    (ht : ((∀ x, (F.toFun (x, bottomRadius)).1 < x) ∧
            (∀ x, x < (F.toFun (x, topRadius)).1)) ∨
          ((∀ x, x < (F.toFun (x, bottomRadius)).1) ∧
            (∀ x, (F.toFun (x, topRadius)).1 < x))) :
    ∃ U V : Set ClosedStrip, IsLiftedReturningDisk F 1 U ∧
      IsLiftedReturningDisk F (-1) V := by
  rcases ht with ⟨hl, hu⟩ | ⟨hl, hu⟩
  · exact actual_opposite_twist_returning_disks F he hl hu
  · obtain ⟨U, hU⟩ := exists_native_lifted_returning_disk F he 1 (Or.inl rfl) bottomRadius
      (actual_lift_preserves_bottom F he) (fun x => by
        simpa [directedDisplacement] using sub_pos.mpr (hl x))
    obtain ⟨V, hV⟩ := exists_native_lifted_returning_disk F he (-1) (Or.inr rfl) topRadius
      (actual_lift_preserves_top F he) (fun x => by
        simp [directedDisplacement]; linarith [hu x])
    exact ⟨U, V, hU, hV⟩

#print axioms actual_lift_preserves_interior
#print axioms mem_closure_radialInterior
#print axioms exists_native_lifted_returning_disk
#print axioms actual_opposite_twist_returning_disks
#print axioms actual_either_opposite_twist_returning_disks
end CannasHarness.Ch05ActualReturningDisks
