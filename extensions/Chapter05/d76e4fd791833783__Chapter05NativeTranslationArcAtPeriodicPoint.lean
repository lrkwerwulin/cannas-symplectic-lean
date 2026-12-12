import CannasHarness.Chapter05CompactMovesInPuncturedPlane
import CannasHarness.Chapter05TangentFreePlaneDisk
import Mathlib.Analysis.Normed.Affine.AddTorsor

/-! The actual simple translation arc through a specified nonfixed
center after a conjugacy fixing the original fixed set and the center.
Its two radial legs meet only at the center; the exact image intersection
includes the genuine two-cycle exception. No Jordan or index theorem is
used or claimed here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05NativeTranslationArcAtPeriodicPoint
open Set Function Metric Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05CountableActualPlaneFixedSet
  Ch05CompactMovesInPuncturedPlane Ch05TangentFreePlaneDisk

def TranslationArcAt {f : Plane ≃ₜ Plane} (m p : Plane) (α : Path p (f p)) : Prop :=
  Injective α ∧ m ∈ range α ∧ m ≠ p ∧ m ≠ f p ∧
    range α ∩ (f '' range α) = ({p, f p} : Set Plane) ∩ {f p, f (f p)}

private theorem radial_dist (m a : Plane) {r : ℝ} (ha : a ∈ sphere m r) (t : I) :
    dist (Path.segment m a t) m = (t : ℝ) * r := by
  rw [Path.segment_apply, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg t.2.1,
    dist_comm m a, mem_sphere.mp ha]

private theorem radial_time_eq {m a b : Plane} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere m r) (hb : b ∈ sphere m r) {s t : I}
    (h : Path.segment m a s = Path.segment m b t) : s = t := by
  have hd := congrArg (fun p : Plane => dist p m) h
  rw [radial_dist m a ha, radial_dist m b hb] at hd
  exact Subtype.ext (mul_right_cancel₀ hr.ne' hd)

private theorem radial_legs_meet_only_at_center {m a b : Plane} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere m r) (hb : b ∈ sphere m r) (hab : a ≠ b) {s t : I}
    (h : Path.segment m a s = Path.segment m b t) : s = 0 ∧ t = 0 := by
  have he := radial_time_eq hr ha hb h
  subst t
  have hz : s = 0 := by
    by_contra hn
    have hn' : (s : ℝ) ≠ 0 := fun h => hn (Subtype.ext h)
    rw [Path.segment_apply, Path.segment_apply, AffineMap.lineMap_apply_module',
      AffineMap.lineMap_apply_module'] at h
    have hsub : a - m = b - m := (smul_right_injective Plane hn') (add_right_cancel h)
    exact hab (by simpa only [sub_add_cancel] using congrArg (fun q : Plane => q + m) hsub)
  exact ⟨hz, hz⟩

private def radialArc (m a b : Plane) : Path a b :=
  (Path.segment m a).symm.trans (Path.segment m b)

private def leftArg (t : I) (ht : (t : ℝ) ≤ 1 / 2) : I :=
  unitInterval.symm ⟨2 * (t : ℝ), (mul_pos_mem_iff zero_lt_two).2 ⟨t.2.1, ht⟩⟩

private def rightArg (t : I) (ht : ¬ (t : ℝ) ≤ 1 / 2) : I :=
  ⟨2 * (t : ℝ) - 1, two_mul_sub_one_mem_iff.2 ⟨(not_le.1 ht).le, t.2.2⟩⟩

private theorem radialArc_left (m a b : Plane) (t : I) (ht : (t : ℝ) ≤ 1 / 2) :
    radialArc m a b t = Path.segment m a (leftArg t ht) := by
  rw [radialArc, Path.trans_apply, dif_pos ht, Path.symm_apply]
  rfl

private theorem radialArc_right (m a b : Plane) (t : I) (ht : ¬ (t : ℝ) ≤ 1 / 2) :
    radialArc m a b t = Path.segment m b (rightArg t ht) := by
  rw [radialArc, Path.trans_apply, dif_neg ht]
  rfl

private theorem rightArg_ne_zero (t : I) (ht : ¬ (t : ℝ) ≤ 1 / 2) : rightArg t ht ≠ 0 := by
  intro h
  have h' := congrArg (fun t : I => (t : ℝ)) h
  change 2 * (t : ℝ) - 1 = 0 at h'
  exact ht (by linarith)

private theorem radialArc_injective {m a b : Plane} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere m r) (hb : b ∈ sphere m r) (hab : a ≠ b) :
    Injective (radialArc m a b) := by
  intro s t he
  by_cases hs : (s : ℝ) ≤ 1 / 2
  · rw [radialArc_left m a b s hs] at he
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [radialArc_left m a b t ht] at he
      have hh := congrArg (fun u : I => (u : ℝ)) (radial_time_eq hr ha ha he)
      simp only [leftArg, unitInterval.coe_symm_eq] at hh
      exact Subtype.ext (by linarith)
    · rw [radialArc_right m a b t ht] at he
      exact False.elim (rightArg_ne_zero t ht (radial_legs_meet_only_at_center hr ha hb hab he).2)
  · rw [radialArc_right m a b s hs] at he
    by_cases ht : (t : ℝ) ≤ 1 / 2
    · rw [radialArc_left m a b t ht] at he
      exact False.elim (rightArg_ne_zero s hs (radial_legs_meet_only_at_center hr ha hb hab he.symm).2)
    · rw [radialArc_right m a b t ht] at he
      have hh := congrArg (fun u : I => (u : ℝ)) (radial_time_eq hr hb hb he)
      change 2 * (s : ℝ) - 1 = 2 * (t : ℝ) - 1 at hh
      exact Subtype.ext (by linarith)

private theorem segment_endpoint_or_ball {m a : Plane} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere m r) {x : Plane} (hx : x ∈ range (Path.segment m a)) :
    x = a ∨ x ∈ ball m r := by
  obtain ⟨t, rfl⟩ := hx
  by_cases ht : t = 1
  · exact Or.inl (ht ▸ (Path.segment m a).target)
  · refine Or.inr (mem_ball.mpr ?_)
    rw [radial_dist m a ha]
    have hlt : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h => ht (Subtype.ext h))
    simpa only [one_mul] using mul_lt_mul_of_pos_right hlt hr

private theorem radialArc_endpoint_or_ball {m a b : Plane} {r : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere m r) (hb : b ∈ sphere m r) {x : Plane} (hx : x ∈ range (radialArc m a b)) :
    x ∈ ({a, b} : Set Plane) ∨ x ∈ ball m r := by
  rw [radialArc, Path.trans_range, Path.symm_range] at hx
  rcases hx with hx | hx
  · exact (segment_endpoint_or_ball hr ha hx).imp (fun h => Or.inl h) id
  · exact (segment_endpoint_or_ball hr hb hx).imp (fun h => Or.inr h) id

private theorem radialArc_endpoints_mem (m a b : Plane) :
    ({a, b} : Set Plane) ⊆ range (radialArc m a b) := by
  intro x hx
  rcases hx with h | h
  · exact ⟨0, (radialArc m a b).source.trans h.symm⟩
  · exact ⟨1, (radialArc m a b).target.trans h.symm⟩

/-- A native translation arc through the given nonfixed center after a
conjugacy that fixes every original fixed point and the center. -/
theorem conjugate_has_actual_translation_arc (f : Plane ≃ₜ Plane) (m : Plane)
    (hcount : (planeFixedSet f).Countable) (hm : f m ≠ m) :
    ∃ (A : Plane ≃ₜ Plane), A m = m ∧ (∀ x, f x = x → A x = x) ∧
    let g : Plane ≃ₜ Plane := (A.symm.trans f).trans A
    ∃ (p : Plane) (α : Path p (g p)), TranslationArcAt m p α := by
  obtain ⟨A, R, _, hAm, hAf, hnear, hfree⟩ := conjugate_image_into_no_fix_disk f m hcount hm
  let g : Plane ≃ₜ Plane := (A.symm.trans f).trans A
  have hgfix (q : Plane) : g q = q ↔ f q = q := conjugate_preserving_fix_iff f A hAf q
  have hgm : g m ≠ m := fun h => hm ((hgfix m).mp h)
  obtain ⟨r, p, hr, hrR, hd1, hd2, hp, hgp⟩ := nonfixed_center_has_tangent_free_disk g m hgm
  have hrR' : r < R := hrR.trans_lt (mem_ball.mp hnear)
  have hpne : p ≠ g p := fun hp' => Set.disjoint_left.mp hfree
    ((mem_sphere.mp hp).le.trans hrR'.le) ((hgfix p).mp hp'.symm)
  let α := radialArc m p (g p)
  have hal (x : Plane) (hx : x ∈ range α) : x ∈ ({p, g p} : Set Plane) ∨ x ∈ ball m r :=
    radialArc_endpoint_or_ball hr hp hgp hx
  have hcl : range α ⊆ closedBall m r := by
    intro x hx
    rcases hal x hx with (he | he) | hb
    · rw [he]; exact sphere_subset_closedBall hp
    · rw [show x = g p from he]; exact sphere_subset_closedBall hgp
    · exact ball_subset_closedBall hb
  have hmα : m ∈ range α := by
    unfold α radialArc
    rw [Path.trans_range, Path.symm_range]
    exact Or.inl ⟨0, (Path.segment m p).source⟩
  have hne (x : Plane) (hx : x ∈ sphere m r) : m ≠ x := by
    intro h
    have hd := mem_sphere.mp hx
    rw [← h, dist_self] at hd
    exact hr.ne' hd.symm
  refine ⟨A, hAm, hAf, p, α, radialArc_injective hr hp hgp hpne, hmα, hne p hp, hne _ hgp, ?_⟩
  apply Set.Subset.antisymm
  · rintro x ⟨hx, q, hq, rfl⟩
    constructor
    · exact (hal (g q) hx).resolve_right (fun h =>
        Set.disjoint_left.mp hd1 h ⟨q, hcl hq, rfl⟩)
    · have hqe := (hal q hq).resolve_right (fun h =>
        Set.disjoint_left.mp hd2 (hcl hx) ⟨q, h, rfl⟩)
      rcases hqe with he | he
      · exact Or.inl (congrArg g he)
      · exact Or.inr (congrArg g (show q = g p from he))
  · rintro x ⟨hx, he | he⟩
    · exact ⟨radialArc_endpoints_mem m p (g p) hx, p,
        radialArc_endpoints_mem m p (g p) (Or.inl rfl), he.symm⟩
    · exact ⟨radialArc_endpoints_mem m p (g p) hx, g p,
        radialArc_endpoints_mem m p (g p) (Or.inr rfl), (show x = g (g p) from he).symm⟩

#print axioms conjugate_has_actual_translation_arc
end CannasHarness.Ch05NativeTranslationArcAtPeriodicPoint
