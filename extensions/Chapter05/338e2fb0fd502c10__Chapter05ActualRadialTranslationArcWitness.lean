import CannasHarness.Chapter05AxisChartSupportedArcSurgery

/-! Recover the actual radial parametrization, not merely an
existential translation arc. The native tangent collision supplies
the exact two equal-radius legs; their verified ambient chart supplies
injectivity and the later supported cut operations. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05ActualRadialTranslationArcWitness
open Set Function Topology Metric unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05CountableActualPlaneFixedSet Ch05CompactMovesInPuncturedPlane Ch05TangentFreePlaneDisk
  Ch05NativeRadialArcStraightening

private theorem segment_only_endpoint_or_open_ball (m x : Plane) {r : ℝ} (hr : 0 < r)
    (hx : x ∈ sphere m r) {z : Plane} (hz : z ∈ range (Path.segment m x)) :
    z = x ∨ z ∈ ball m r := by
  obtain ⟨t, rfl⟩ := hz
  by_cases h : t = 1
  · exact Or.inl (h ▸ (Path.segment m x).target)
  · have ht : (t : ℝ) < 1 := lt_of_le_of_ne t.2.2 (fun h0 => h (Subtype.ext h0))
    right
    rw [mem_ball, Path.segment_apply, dist_lineMap_left, Real.norm_eq_abs, abs_of_nonneg t.2.1,
      dist_comm m x, mem_sphere.mp hx]
    simpa only [one_mul] using mul_lt_mul_of_pos_right ht hr

private theorem exact_radial_endpoint_or_inner (m a b : Plane) {r : ℝ} (hr : 0 < r)
    (ha : a ∈ sphere m r) (hb : b ∈ sphere m r) {z : Plane}
    (hz : z ∈ range (nativeRadialArc m a b)) :
    z ∈ ({a,b} : Set Plane) ∨ z ∈ ball m r := by
  rw [nativeRadialArc, Path.trans_range, Path.symm_range] at hz
  rcases hz with (h|h)
  · exact (segment_only_endpoint_or_open_ball m a hr ha h).imp (fun h => Or.inl h) id
  · exact (segment_only_endpoint_or_open_ball m b hr hb h).imp (fun h => Or.inr h) id

private theorem radial_endpoints_in_range (m a b : Plane) :
    ({a,b} : Set Plane) ⊆ range (nativeRadialArc m a b) := by
  rintro z (hz|hz)
  · exact ⟨0,(nativeRadialArc m a b).source.trans hz.symm⟩
  · exact ⟨1,(nativeRadialArc m a b).target.trans hz.symm⟩

theorem actual_radial_tangent_arc_and_chart (g : Plane ≃ₜ Plane) {m p : Plane} {r : ℝ}
    (hr : 0 < r) (h₁ : Disjoint (ball m r) (g '' closedBall m r))
    (h₂ : Disjoint (closedBall m r) (g '' ball m r))
    (hp : p ∈ sphere m r) (hq : g p ∈ sphere m r) (hne : p ≠ g p) :
    TranslationArcAt m p (nativeRadialArc m p (g p)) ∧
      Nonempty (OrderedAxisChart (nativeRadialArc m p (g p))) := by
  let P := nativeRadialArc m p (g p)
  obtain ⟨A⟩ := ordered_chart_native_radial_arc hr hp hq hne
  have hI (z : Plane) (hz : z ∈ range P) : z ∈ ({p,g p} : Set Plane) ∨ z ∈ ball m r :=
    exact_radial_endpoint_or_inner m p (g p) hr hp hq hz
  have hP : range P ⊆ closedBall m r := by
    intro z hz
    rcases hI z hz with (he|he)|h
    · rw [show z = p from he]; exact sphere_subset_closedBall hp
    · rw [show z = g p from he]; exact sphere_subset_closedBall hq
    · exact ball_subset_closedBall h
  have hC : m ∈ range P := by
    unfold P nativeRadialArc
    rw [Path.trans_range, Path.symm_range]
    exact Or.inl ⟨0,(Path.segment m p).source⟩
  have he (z : Plane) (hz : z ∈ sphere m r) : m ≠ z := by
    intro h
    have hd := mem_sphere.mp hz
    rw [← h,dist_self] at hd
    exact hr.ne' hd.symm
  refine ⟨⟨ordered_axis_chart_injective A,hC,he _ hp,he _ hq,?_⟩,⟨A⟩⟩
  apply subset_antisymm
  · rintro z ⟨hz,w,hw,rfl⟩
    constructor
    · exact (hI _ hz).resolve_right (fun h => Set.disjoint_left.mp h₁ h ⟨w,hP hw,rfl⟩)
    · rcases (hI _ hw).resolve_right (fun h => Set.disjoint_left.mp h₂ (hP hz) ⟨w,h,rfl⟩) with (h|h)
      · exact Or.inl (congrArg g h)
      · exact Or.inr (congrArg g (show w = g p from h))
  · rintro z ⟨hz,(he|he)⟩
    · exact ⟨radial_endpoints_in_range _ _ _ hz,p,
        radial_endpoints_in_range _ _ _ (Or.inl rfl),he.symm⟩
    · exact ⟨radial_endpoints_in_range _ _ _ hz,g p,
        radial_endpoints_in_range _ _ _ (Or.inr rfl),(show z = g (g p) from he).symm⟩

/-- Exact shape and genuine chart survive through the original
fixed-set-preserving conjugacy at the periodic center. -/
theorem conjugate_has_exact_radial_translation_arc_and_chart (f : Plane ≃ₜ Plane) (m : Plane)
    (hcount : (planeFixedSet f).Countable) (hm : f m ≠ m) :
    ∃ A : Plane ≃ₜ Plane, A m = m ∧ (∀ x, f x = x → A x = x) ∧
      let g : Plane ≃ₜ Plane := (A.symm.trans f).trans A
      ∃ (r : ℝ) (p : Plane), 0 < r ∧ p ∈ sphere m r ∧ g p ∈ sphere m r ∧
        TranslationArcAt m p (nativeRadialArc m p (g p)) ∧
          Nonempty (OrderedAxisChart (nativeRadialArc m p (g p))) := by
  obtain ⟨A,R,_,hAm,hAf,hnear,hfree⟩ := conjugate_image_into_no_fix_disk f m hcount hm
  let g : Plane ≃ₜ Plane := (A.symm.trans f).trans A
  have hfix (q : Plane) : g q = q ↔ f q = q := conjugate_preserving_fix_iff f A hAf q
  have hgm : g m ≠ m := fun h => hm ((hfix m).mp h)
  obtain ⟨r,p,hr,hr₀,h₁,h₂,hp,hq⟩ := nonfixed_center_has_tangent_free_disk g m hgm
  have hR : r < R := hr₀.trans_lt (mem_ball.mp hnear)
  have hne : p ≠ g p := fun h => Set.disjoint_left.mp hfree
    ((mem_sphere.mp hp).le.trans hR.le) ((hfix p).mp h.symm)
  obtain ⟨hα,hAxis⟩ := actual_radial_tangent_arc_and_chart g hr h₁ h₂ hp hq hne
  exact ⟨A,hAm,hAf,r,p,hr,hp,hq,hα,hAxis⟩

#print axioms actual_radial_tangent_arc_and_chart
#print axioms conjugate_has_exact_radial_translation_arc_and_chart
end CannasHarness.Ch05ActualRadialTranslationArcWitness
