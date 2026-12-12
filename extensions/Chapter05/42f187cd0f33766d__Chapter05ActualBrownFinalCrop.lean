import CannasHarness.Chapter05ActualBrownFirstCrop
import CannasHarness.Chapter05ActualRadialTranslationArcWitness

/-! Second actual Brown crop. Its tail is a piece of the genuine
Nth image of the original radial arc; the start of that image is
strictly before it. The first modification gives the exact incidence
that makes a neighborhood of the tail free. The chart on the tail
comes from the original ambient chart transported through the actual
Nth iterate, not an arbitrary arc-taming statement. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05ActualBrownFinalCrop
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc Ch05IteratedTranslationArcIncidence Ch05NativeFirstContactJordanLoop
  Ch05BrownPrefixFreeNeighborhood Ch05NativeRadialArcStraightening Ch05AxisChartSupportedArcSurgery
  Ch05ActualBrownFirstCrop

def finalOrbitTail {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)} (F : FirstArcContact g α) :
    Set Plane := orbitArc g α F.iterate '' Icc F.entry 1

def finalOrbitPrefix {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)} (F : FirstArcContact g α) :
    Set Plane := orbitArc g α F.iterate '' Icc 0 F.entry

theorem actual_tail_excludes_old_start {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    (hα : Injective α) (F : FirstArcContact g α) (hentry : 0 < F.entry) :
    orbitPoint g p F.iterate ∉ finalOrbitTail F := by
  rintro ⟨t,ht,he⟩
  have h := orbitArc_injective g α hα F.iterate (he.trans (orbitArc g α F.iterate).source.symm)
  exact (not_le_of_gt hentry) (h ▸ ht.1)

private def iterateIsHomeomorph (g : Plane ≃ₜ Plane) : ℕ → Plane ≃ₜ Plane
  | 0 => Homeomorph.refl _
  | n + 1 => (iterateIsHomeomorph g n).trans g

private theorem iterateIsHomeomorph_apply (g : Plane ≃ₜ Plane) (n : ℕ) (x : Plane) :
    iterateIsHomeomorph g n x = (g : Plane → Plane)^[n] x := by
  induction n with
  | zero => rfl
  | succ j ih =>
    change g (iterateIsHomeomorph g j x) = _
    rw [ih,Function.iterate_succ_apply']

def ordered_axis_chart_iterated_arc {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    (A : OrderedAxisChart α) (n : ℕ) : OrderedAxisChart (orbitArc g α n) where
  coords := (iterateIsHomeomorph g n).symm.trans A.coords
  on_axis t := by
    change (A.coords ((iterateIsHomeomorph g n).symm ((g : Plane → Plane)^[n] (α t)))).2 = 0
    rw [← iterateIsHomeomorph_apply,Homeomorph.symm_apply_apply]
    exact A.on_axis t
  strictly_increasing := by
    intro s t hst
    change (A.coords ((iterateIsHomeomorph g n).symm ((g : Plane → Plane)^[n] (α s)))).1 <
      (A.coords ((iterateIsHomeomorph g n).symm ((g : Plane → Plane)^[n] (α t)))).1
    rw [← iterateIsHomeomorph_apply g n (α s),← iterateIsHomeomorph_apply g n (α t),
      Homeomorph.symm_apply_apply,Homeomorph.symm_apply_apply]
    exact A.strictly_increasing hst

theorem tail_disjoint_from_earlier_arcs {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    (F : FirstArcContact g α) (hentry : 0 < F.entry) :
    Disjoint (finalOrbitTail F) (previousOrbitArcs α F.iterate) := by
  apply Set.disjoint_left.mpr
  intro w hw hprev
  obtain ⟨j,hj⟩ := mem_iUnion.mp hprev
  obtain ⟨hjN,hx⟩ := mem_iUnion.mp hj
  obtain ⟨hl,hh⟩ := Finset.mem_Ico.mp hjN
  have hxr : w ∈ range (orbitArc g α F.iterate) := image_subset_range _ _ hw
  by_cases he : j + 1 = F.iterate
  · have hI : w ∈ range (orbitArc g α j) ∩ range (orbitArc g α (j + 1)) := ⟨hx,he.symm ▸ hxr⟩
    rw [orbitArc_adjacent_inter_eq hα h2,he] at hI
    exact actual_tail_excludes_old_start hα.1 F hentry ((mem_singleton_iff.mp hI) ▸ hw)
  · exact Set.disjoint_left.mp (orbitArc_before_return_disjoint F (i := j) (j := F.iterate)
      (by omega) (by omega)) hx hxr

private theorem modified_adjacent_iterates_inter {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    {F : FirstArcContact g α} (B : FirstBrownCrop F) :
    let Iₙ : Plane → Plane := (B.modified : Plane → Plane)^[F.iterate]
    Iₙ '' B.cropped ∩ B.modified '' (Iₙ '' B.cropped) = {Iₙ (g p)} := by
  let Iₙ : Plane → Plane := (B.modified : Plane → Plane)^[F.iterate]
  have he : (B.modified : Plane → Plane) ∘ Iₙ = Iₙ ∘ B.modified := by
    funext x
    change B.modified ((B.modified : Plane → Plane)^[F.iterate] x) =
      (B.modified : Plane → Plane)^[F.iterate] (B.modified x)
    calc
      _ = (B.modified : Plane → Plane)^[F.iterate + 1] x :=
        (Function.iterate_succ_apply' (B.modified : Plane → Plane) F.iterate x).symm
      _ = _ := Function.iterate_succ_apply (B.modified : Plane → Plane) F.iterate x
  change Iₙ '' B.cropped ∩ B.modified '' (Iₙ '' B.cropped) = {Iₙ (g p)}
  rw [← Set.image_comp (B.modified : Plane → Plane) Iₙ,he,Set.image_comp,
    ← Set.image_inter (B.modified.injective.iterate F.iterate),B.first_modified_cropped_inter_first_image hα h2,
    Set.image_singleton]

theorem tail_free_for_actual_first_modified_map {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    {F : FirstArcContact g α} (B : FirstBrownCrop F) (hentry : 0 < F.entry) :
    Disjoint (finalOrbitTail F) (B.modified '' finalOrbitTail F) := by
  apply Set.disjoint_left.mpr
  intro z hz hd
  let Iₙ : Plane → Plane := (B.modified : Plane → Plane)^[F.iterate]
  have hN := F.iterate_ge_two
  have hI : Iₙ '' B.cropped = range (orbitArc g α F.iterate) :=
    B.first_modified_iterate_image (by omega) le_rfl
  have hsub : finalOrbitTail F ⊆ Iₙ '' B.cropped := by rw [hI]; exact image_subset_range _ _
  have he : z ∈ Iₙ '' B.cropped ∩ B.modified '' (Iₙ '' B.cropped) :=
    ⟨hsub hz,image_mono hsub hd⟩
  rw [modified_adjacent_iterates_inter hα h2 B] at he
  obtain ⟨w,hw,hwz⟩ := hd
  have he' : B.modified w = B.modified (Iₙ B.croppedPoint) := by
    calc
      _ = Iₙ (g p) := hwz.trans (mem_singleton_iff.mp he)
      _ = Iₙ (B.modified B.croppedPoint) := congrArg Iₙ B.modified_croppedPoint.symm
      _ = _ := by
        change (B.modified : Plane → Plane)^[F.iterate] (B.modified B.croppedPoint) =
          B.modified ((B.modified : Plane → Plane)^[F.iterate] B.croppedPoint)
        calc
          _ = (B.modified : Plane → Plane)^[F.iterate + 1] B.croppedPoint :=
            (Function.iterate_succ_apply (B.modified : Plane → Plane) F.iterate B.croppedPoint).symm
          _ = _ := Function.iterate_succ_apply' (B.modified : Plane → Plane) F.iterate B.croppedPoint
  have hw₀ : w = orbitPoint g p F.iterate :=
    (B.modified.injective he').trans (B.first_modified_iterate_croppedPoint (by omega) le_rfl)
  exact actual_tail_excludes_old_start hα.1 F hentry (hw₀ ▸ hw)

private theorem compact_free_set_has_free_open_nbhd_avoiding_closed
    (f : Plane ≃ₜ Plane) {C D : Set Plane} (hc : IsCompact C) (hd : IsClosed D)
    (hf : Disjoint C (f '' C)) (hCD : Disjoint C D) :
    ∃ U : Set Plane, IsOpen U ∧ C ⊆ U ∧ Disjoint U (f '' U) ∧ Disjoint U D := by
  obtain ⟨V,W,hV,hW,hCV,hCW,hVW⟩ := normal_separation hc.isClosed (hc.image f.continuous).isClosed hf
  let U := (V ∩ f ⁻¹' W) ∩ Dᶜ
  refine ⟨U,(hV.inter (hW.preimage f.continuous)).inter hd.isOpen_compl,?_,?_,?_⟩
  · exact fun x hx => ⟨⟨hCV hx,hCW ⟨x,hx,rfl⟩⟩,fun hxD => Set.disjoint_left.mp hCD hx hxD⟩
  · exact hVW.mono (fun _ hx => hx.1.1) (by rintro _ ⟨x,hx,rfl⟩; exact hx.1.2)
  · exact Disjoint.mono_left (fun _ hx => hx.2) disjoint_compl_left

structure FinalBrownCrop {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    {F : FirstArcContact g α} (B : FirstBrownCrop F) where
  support_open : Set Plane
  open_support : IsOpen support_open
  free_support : Disjoint support_open (B.modified '' support_open)
  avoids_intermediate : Disjoint support_open (previousOrbitArcs α F.iterate)
  iso : ArcCutAmbientIsotopy support_open
  moves_final_endpoint : iso.family 1 ((orbitArc g α F.iterate) 1) = B.croppedPoint
  recrops : iso.family 1 '' range (orbitArc g α F.iterate) = finalOrbitPrefix F

theorem actual_final_brown_crop_exists {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    {F : FirstArcContact g α} (B : FirstBrownCrop F) (A : OrderedAxisChart α) :
    Nonempty (FinalBrownCrop B) := by
  have he0 := firstContact_entry_pos hα h2 F
  have hc : IsCompact (finalOrbitTail F) := isCompact_Icc.image (orbitArc g α F.iterate).continuous
  obtain ⟨U,hUo,hsub,hUfree,hUprev⟩ := compact_free_set_has_free_open_nbhd_avoiding_closed
    B.modified hc (previousOrbitArcs_closed α F.iterate)
      (tail_free_for_actual_first_modified_map hα h2 B he0) (tail_disjoint_from_earlier_arcs hα h2 F he0)
  obtain ⟨S,hS,hCrop⟩ := actual_ordered_arc_shorten_in_tail_open
    (ordered_axis_chart_iterated_arc A F.iterate) he0 hUo hsub
  have hcut : orbitArc g α F.iterate F.entry = B.croppedPoint := B.cut_hits.symm
  exact ⟨⟨U,hUo,hUfree,hUprev,S,
    (congrArg (S.family 1) (orbitArc g α F.iterate).target).trans (hS.trans hcut),hCrop⟩⟩

#print axioms ordered_axis_chart_iterated_arc
#print axioms tail_disjoint_from_earlier_arcs
#print axioms tail_free_for_actual_first_modified_map
#print axioms actual_final_brown_crop_exists
end CannasHarness.Ch05ActualBrownFinalCrop
