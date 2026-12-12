import CannasHarness.Chapter05ActualBrownDoubleCrop

/-! The normalized cyclic arc union is exactly the same first-contact
Jordan curve as the original unmodified two crops and intermediate
arcs. No fixed points enter this curve. This provides the native
input for the as-yet separate last disk comparison. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05ActualBrownCyclicJordanBoundary
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc Ch05IteratedTranslationArcIncidence Ch05NativeFirstContactJordanLoop
  Ch05SimplePathCutAndJoin Ch05SimpleLoopCircleEmbedding Ch05NativeRadialArcStraightening
  Ch05ActualBrownFirstCrop Ch05ActualBrownFinalCrop

private theorem fixed_free_initial_arc {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    {x : Plane} (hx : x ∈ range α) : g x ≠ x := by
  intro hh
  have hm : x ∈ range α ∩ g '' range α := ⟨hx,x,hx,hh⟩
  rw [adjacent_arc_inter_eq_successor hα h2] at hm
  have he : x = g p := mem_singleton_iff.mp hm
  rw [he] at hh
  exact endpoint_ne_successor g α hα.1 (g.injective hh).symm

private theorem fixed_free_on_old_orbit_arc {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p) (i : ℕ)
    {x : Plane} (hx : x ∈ range (orbitArc g α i)) : g x ≠ x := by
  rw [orbitArc_range] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  intro hf
  apply fixed_free_initial_arc hα h2 hz
  apply (g.injective.iterate i)
  rw [← Function.iterate_succ_apply (g : Plane → Plane) i z,Function.iterate_succ_apply']
  exact hf

/-- The exact same literal loop and its embedded unit circle, now
written as a cyclic union of the cropped translation arc and its
genuine iterates under the doubly modified map. -/
theorem doubly_cropped_arc_orbit_is_exact_first_contact_jordan
    {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)}
    (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p) {F : FirstArcContact g α}
    {B : FirstBrownCrop F} (D : FinalBrownCrop B) :
    ∃ L : Path (firstContactPoint F) (firstContactPoint F),
      InjOn L (Iio (1 : I)) ∧
      range L = (⋃ i ∈ Finset.range (F.iterate + 1),
        (D.doubleModified : Plane → Plane)^[i] '' B.cropped) ∧
      (∀ x ∈ range L, D.doubleModified x ≠ x) ∧
      ∃ J : C(Circle,Plane), IsClosedEmbedding J ∧ range J = range L := by
  obtain ⟨s,hs,_,_,hEnd,hL⟩ := non_two_cycle_firstContact_simple_jordan_loop hα h2 F
  have he : s = B.cut := hα.1 (hs.trans B.cut_hits.symm)
  subst s
  let P := intermediateJoin (α := α) (initialCut F B.cut B.cut_hits) (F.iterate - 1)
  let Q := finalCut F
  let L := (P.cast rfl hEnd).trans Q
  have hN := F.iterate_ge_two
  have hPrefix : range (initialCut F B.cut B.cut_hits) = B.cropped :=
    cutPath_range_eq_exact_Icc α (unitInterval.le_one B.cut)
  have hFinal : range Q = finalOrbitPrefix F :=
    cutPath_range_eq_exact_Icc (orbitArc g α F.iterate) (unitInterval.nonneg F.entry)
  have hR (x : Plane) :
      x ∈ range L ↔ x ∈ B.cropped ∨
        (∃ i : ℕ, 0 < i ∧ i ≤ F.iterate - 1 ∧ x ∈ range (orbitArc g α i)) ∨
        x ∈ finalOrbitPrefix F := by
    change x ∈ range ((P.cast rfl hEnd).trans Q) ↔ _
    rw [Path.trans_range,Set.mem_union]
    change (x ∈ range P ∨ x ∈ range Q) ↔ _
    rw [show x ∈ range P ↔ _ from
      intermediateJoin_range_cases (α := α) (initialCut F B.cut B.cut_hits) (F.iterate-1) x,
      hPrefix,hFinal]
    exact or_assoc
  refine ⟨L,hL,?_ ,?_ ,simple_loop_has_actual_jordan_curve L hL⟩
  · ext x
    rw [hR]
    constructor
    · rintro (h|⟨i,hi,hiN,h⟩|h)
      · apply mem_iUnion.mpr
        refine ⟨0,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
        simpa only [Function.iterate_zero,Set.image_id] using h
      · apply mem_iUnion.mpr
        refine ⟨i,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
        rw [D.double_modified_retains_intermediate_images (by omega) (by omega)]
        exact h
      · apply mem_iUnion.mpr
        refine ⟨F.iterate,mem_iUnion.mpr ⟨Finset.mem_range.mpr (by omega),?_⟩⟩
        rwa [D.double_modified_last_iterate_recropped]
    · intro hx
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      obtain ⟨hiN',hiX⟩ := mem_iUnion.mp hi
      have hiN := Finset.mem_range.mp hiN'
      by_cases h0 : i = 0
      · subst i; left
        simpa only [Function.iterate_zero,Set.image_id] using hiX
      by_cases hF : i = F.iterate
      · subst i; right; right
        rwa [D.double_modified_last_iterate_recropped] at hiX
      · refine Or.inr (Or.inl ⟨i,by omega,by omega,?_⟩)
        rwa [D.double_modified_retains_intermediate_images (by omega) (by omega)] at hiX
  · intro x hx he
    have hg := (D.both_modifications_preserve_original_fixed_points x).mp he
    rcases (hR x).1 hx with (h|⟨i,hi,hiN,h⟩|h)
    · exact fixed_free_initial_arc hα h2 (B.cropped_subset h) hg
    · exact fixed_free_on_old_orbit_arc hα h2 i h hg
    · exact fixed_free_on_old_orbit_arc hα h2 F.iterate (image_subset_range _ _ h) hg

#print axioms doubly_cropped_arc_orbit_is_exact_first_contact_jordan
end CannasHarness.Ch05ActualBrownCyclicJordanBoundary
