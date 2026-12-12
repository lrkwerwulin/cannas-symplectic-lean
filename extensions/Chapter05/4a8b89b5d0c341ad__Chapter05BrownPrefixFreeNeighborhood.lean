import CannasHarness.Chapter05NativeFirstContactJordanLoop

/-! The exact initial part [p,x] of Brown's general first-contact arc
has a free open neighborhood that is disjoint from all earlier
intermediate iterates. This proves support separation for the first
modification, without assuming an ambient straightening or a disk
homeomorphism. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05BrownPrefixFreeNeighborhood
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc Ch05IteratedTranslationArcIncidence
  Ch05NativeFirstContactJordanLoop

def prefixTrace {p q : Plane} (α : Path p q) (s : I) : Set Plane := α '' Icc 0 s

def previousOrbitArcs {g : Plane ≃ₜ Plane} {p : Plane} (α : Path p (g p)) (N : ℕ) :
    Set Plane :=
  ⋃ i ∈ Finset.Ico 1 N, range (orbitArc g α i)

theorem prefixTrace_compact {p q : Plane} (α : Path p q) (s : I) :
    IsCompact (prefixTrace α s) := isCompact_Icc.image α.continuous

theorem previousOrbitArcs_closed {g : Plane ≃ₜ Plane} {p : Plane} (α : Path p (g p)) (N : ℕ) :
    IsClosed (previousOrbitArcs α N) := by
  apply isClosed_biUnion_finset
  intro i _
  exact (isCompact_range (orbitArc g α i).continuous).isClosed

private theorem prefix_avoids_own_successor {g : Plane ≃ₜ Plane} {p : Plane}
    {α : Path p (g p)} (hi : Injective α) {s : I} (hs : s < 1) :
    g p ∉ prefixTrace α s := by
  rintro ⟨t,ht,he⟩
  have heq : t = 1 := hi (he.trans α.target.symm)
  exact (not_le_of_gt hs) (heq ▸ ht.2)

theorem prefix_disjoint_from_first_iterates {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    (F : FirstArcContact g α) {s : I} (hs : s < 1) :
    Disjoint (prefixTrace α s) (previousOrbitArcs α F.iterate) := by
  apply Set.disjoint_left.mpr
  intro x hx hu
  obtain ⟨i,hi⟩ := mem_iUnion.mp hu
  obtain ⟨hi',hxi⟩ := mem_iUnion.mp hi
  obtain ⟨hlo,hhi⟩ := Finset.mem_Ico.mp hi'
  have hxr : x ∈ range α := (image_subset_range α _) hx
  by_cases h1 : i = 1
  · subst i
    have hiX : x ∈ g '' range α := by simpa only [orbitArc_range, Function.iterate_one] using hxi
    have hInt := show x ∈ range α ∩ g '' range α from ⟨hxr,hiX⟩
    rw [adjacent_arc_inter_eq_successor hα h2] at hInt
    exact prefix_avoids_own_successor hα.1 hs ((mem_singleton_iff.mp hInt) ▸ hx)
  · exact Set.disjoint_left.mp (F.disjoint_earlier_iterate i (by omega) hhi) hxr
      (orbitArc_range g α i ▸ hxi)

theorem prefix_disjoint_from_its_first_image {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    (F : FirstArcContact g α) {s : I} (hs : s < 1) :
    Disjoint (prefixTrace α s) (g '' prefixTrace α s) := by
  apply (prefix_disjoint_from_first_iterates hα h2 F hs).mono_right
  intro x hx
  have hi : 1 ∈ Finset.Ico 1 F.iterate := Finset.mem_Ico.mpr ⟨le_rfl, by
    have hN := F.iterate_ge_two
    omega⟩
  apply mem_iUnion.mpr
  refine ⟨1, mem_iUnion.mpr ⟨hi, ?_⟩⟩
  rw [orbitArc_range, Function.iterate_one]
  exact image_mono (image_subset_range α _) hx

/-- The needed genuine free open neighborhood of the closed cutoff
prefix. No compactly supported modification has been asserted. -/
theorem cutoff_prefix_has_free_open_neighborhood {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    (F : FirstArcContact g α) {s : I} (hs : s < 1) :
    ∃ U : Set Plane, IsOpen U ∧ prefixTrace α s ⊆ U ∧ Disjoint U (g '' U) ∧
      Disjoint U (previousOrbitArcs α F.iterate) := by
  let A := prefixTrace α s
  let Z := previousOrbitArcs α F.iterate
  have hA : IsCompact A := prefixTrace_compact α s
  obtain ⟨V,W,hV,hW,hAV,hAW,hd⟩ := normal_separation hA.isClosed
    (hA.image g.continuous).isClosed (prefix_disjoint_from_its_first_image hα h2 F hs)
  let U : Set Plane := (V ∩ g ⁻¹' W) ∩ Zᶜ
  refine ⟨U, (hV.inter (hW.preimage g.continuous)).inter
    (previousOrbitArcs_closed α F.iterate).isOpen_compl, ?_, ?_, ?_⟩
  · intro q hq
    refine ⟨⟨hAV hq, hAW ⟨q,hq,rfl⟩⟩, ?_⟩
    exact fun hh => Set.disjoint_left.mp (prefix_disjoint_from_first_iterates hα h2 F hs) hq hh
  · apply hd.mono
    · exact fun _ h => h.1.1
    · rintro _ ⟨q,hq,rfl⟩
      exact hq.1.2
  · exact Disjoint.mono_left (fun _ h => h.2) disjoint_compl_left

/-- Precisely the compact cut determined by the actual earliest return
parameter has the same free-neighborhood property. -/
theorem actual_firstContact_prefix_has_free_open_neighborhood
    {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)}
    (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p) (F : FirstArcContact g α) :
    ∃ (s : I) (U : Set Plane), α s = firstContactPoint F ∧ s < 1 ∧ IsOpen U ∧
      prefixTrace α s ⊆ U ∧ Disjoint U (g '' U) ∧ Disjoint U (previousOrbitArcs α F.iterate) := by
  obtain ⟨s,hs,hs1,_,_⟩ := non_two_cycle_firstContact_simple_jordan_loop hα h2 F
  obtain ⟨U,hU,hsub,hfree,hprev⟩ := cutoff_prefix_has_free_open_neighborhood hα h2 F hs1
  exact ⟨s,U,hs,hs1,hU,hsub,hfree,hprev⟩

#print axioms prefix_disjoint_from_first_iterates
#print axioms cutoff_prefix_has_free_open_neighborhood
#print axioms actual_firstContact_prefix_has_free_open_neighborhood
end CannasHarness.Ch05BrownPrefixFreeNeighborhood
