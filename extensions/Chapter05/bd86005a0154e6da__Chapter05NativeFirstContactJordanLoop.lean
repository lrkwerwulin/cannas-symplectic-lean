import CannasHarness.Chapter05SimplePathCutAndJoin
import CannasHarness.Chapter05SimpleLoopCircleEmbedding
import CannasHarness.Chapter05IteratedTranslationArcIncidence

/-! The actual first-return Jordan loop. In the two-cycle case it is the
original arc plus its image. Otherwise it is the initial cropped arc,
the intermediate orbit arcs, and the final crop ending at first contact.
Exact incidence, not a supplied geometric picture, gives embedding. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05NativeFirstContactJordanLoop
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc Ch05SimplePathCutAndJoin Ch05SimpleLoopCircleEmbedding
  Ch05IteratedTranslationArcIncidence

def initialCut {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    (F : FirstArcContact g α) (s : I) (hs : α s = firstContactPoint F) :
    Path (firstContactPoint F) (orbitPoint g p 1) :=
  (cutPath α s 1).cast hs.symm α.target.symm

def finalCut {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    (F : FirstArcContact g α) :
    Path (orbitPoint g p F.iterate) (firstContactPoint F) :=
  (cutPath (orbitArc g α F.iterate) 0 F.entry).cast (orbitArc g α F.iterate).source.symm rfl

def intermediateJoin {g : Plane ≃ₜ Plane} {p x : Plane} {α : Path p (g p)}
    (P : Path x (orbitPoint g p 1)) : (j : ℕ) → Path x (orbitPoint g p (j + 1))
  | 0 => P
  | j + 1 => (intermediateJoin (α := α) P j).trans (orbitArc g α (j + 1))

theorem intermediateJoin_range_cases {g : Plane ≃ₜ Plane} {p x : Plane} {α : Path p (g p)}
    (P : Path x (orbitPoint g p 1)) (j : ℕ) (q : Plane) :
    q ∈ range (intermediateJoin (α := α) P j) ↔
      q ∈ range P ∨ ∃ i : ℕ, 0 < i ∧ i ≤ j ∧ q ∈ range (orbitArc g α i) := by
  induction j with
  | zero =>
    constructor
    · exact Or.inl
    · rintro (h | ⟨i, hi, hj, _⟩)
      · exact h
      · omega
  | succ j ih =>
    change q ∈ range ((intermediateJoin (α := α) P j).trans (orbitArc g α (j + 1))) ↔ _
    rw [Path.trans_range, Set.mem_union, ih]
    constructor
    · rintro ((h | ⟨i, hi, hj, hq⟩) | h)
      · exact Or.inl h
      · exact Or.inr ⟨i, hi, by omega, hq⟩
      · exact Or.inr ⟨j + 1, by omega, by omega, h⟩
    · rintro (h | ⟨i, hi, hj, hq⟩)
      · exact Or.inl (Or.inl h)
      · by_cases he : i = j + 1
        · exact Or.inr (he ▸ hq)
        · exact Or.inl (Or.inr ⟨i, hi, by omega, hq⟩)

private theorem intermediateJoin_injective {g : Plane ≃ₜ Plane} {m p x : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    (F : FirstArcContact g α) (P : Path x (orbitPoint g p 1))
    (hP : Injective P) (hPα : range P ⊆ range α) :
    ∀ j < F.iterate, Injective (intermediateJoin (α := α) P j) := by
  intro j
  induction j with
  | zero => exact fun _ => hP
  | succ j ih =>
    intro hj
    change Injective ((intermediateJoin (α := α) P j).trans (orbitArc g α (j + 1)))
    apply trans_simple_arc _ _ (ih (by omega)) (orbitArc_injective g α hα.1 _)
    rintro q ⟨hq, hqj⟩
    rcases (intermediateJoin_range_cases (α := α) P j q).mp hq with h0 | ⟨i, hi, hij, hqi⟩
    · have h00 : q ∈ range (orbitArc g α 0) := by
        simpa only [orbitArc_range, Function.iterate_zero, Set.image_id] using hPα h0
      by_cases he : j = 0
      · subst j
        have hmeet : q ∈ range (orbitArc g α 0) ∩ range (orbitArc g α (0 + 1)) := ⟨h00, hqj⟩
        rw [orbitArc_adjacent_inter_eq hα h2] at hmeet
        exact hmeet
      · exact False.elim (Set.disjoint_left.mp
          (orbitArc_before_return_disjoint F (i := 0) (j := j + 1) (by omega) (by omega))
          h00 hqj)
    · by_cases he : i = j
      · subst i
        have hmeet : q ∈ range (orbitArc g α j) ∩ range (orbitArc g α (j + 1)) := ⟨hqi, hqj⟩
        rw [orbitArc_adjacent_inter_eq hα h2] at hmeet
        exact hmeet
      · exact False.elim (Set.disjoint_left.mp
          (orbitArc_before_return_disjoint F (i := i) (j := j + 1) (by omega) (by omega))
          hqi hqj)

/-- The exact two-cycle return: the original translation arc and its
first image join at the two true orbit endpoints. -/
theorem two_cycle_simple_jordan_loop {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) = p) :
    let Q : Path (g p) p := (α.map g.continuous).cast rfl h2.symm
    InjOn (α.trans Q) (Iio (1 : I)) ∧ range (α.trans Q) = range α ∪ g '' range α := by
  let Q : Path (g p) p := (α.map g.continuous).cast rfl h2.symm
  have hQ : Injective Q := g.injective.comp hα.1
  have hQr : range Q = g '' range α := by
    change range ((g : Plane → Plane) ∘ (α : I → Plane)) = _
    exact range_comp _ _
  refine ⟨trans_simple_loop α Q hα.1 hQ ?_, ?_⟩
  · rw [hQr, hα.2.2.2.2]
    exact inter_subset_left
  · rw [Path.trans_range, hQr]

/-- The exact ordered closure of the non-two-cycle first contact, with
nonzero-length initial and final cuts and all intermediate arms. -/
theorem non_two_cycle_firstContact_simple_jordan_loop
    {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)}
    (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p) (F : FirstArcContact g α) :
    ∃ (s : I) (hs : α s = firstContactPoint F), s < 1 ∧ 0 < F.entry ∧
      let P := intermediateJoin (α := α) (initialCut F s hs) (F.iterate - 1)
      let Q := finalCut F
      ∃ hEnd : orbitPoint g p F.iterate = orbitPoint g p (F.iterate - 1 + 1),
        InjOn ((P.cast rfl hEnd).trans Q) (Iio (1 : I)) := by
  obtain ⟨s, hs1, hs⟩ := contact_crop_initial_before_one hα h2 F
  have he0 := firstContact_entry_pos hα h2 F
  let T := initialCut F s hs
  let N := F.iterate
  let j := N - 1
  have hN : 2 ≤ N := F.iterate_ge_two
  have hj : j < N := by dsimp only [j]; omega
  have hjN : j + 1 = N := by dsimp only [j]; omega
  have hEnd : orbitPoint g p N = orbitPoint g p (j + 1) := congrArg (orbitPoint g p) hjN.symm
  let P := (intermediateJoin (α := α) T j).cast rfl hEnd
  let Q := finalCut F
  have hTa : Injective T := cutPath_injective α hα.1 hs1
  have hTα : range T ⊆ range α := cutPath_range_subset_range α s 1
  have hPinj : Injective P := intermediateJoin_injective hα h2 F T hTa hTα j hj
  have hQinj : Injective Q :=
    cutPath_injective (orbitArc g α N) (orbitArc_injective g α hα.1 N) he0
  have hQcrop : range Q ⊆ orbitArc g α N '' Icc 0 F.entry :=
    cutPath_range_subset (orbitArc g α N) he0.le
  have hQr : range Q ⊆ range (orbitArc g α N) :=
    cutPath_range_subset_range (orbitArc g α N) 0 F.entry
  refine ⟨s, hs, hs1, he0, hEnd, trans_simple_loop P Q hPinj hQinj ?_⟩
  rintro q ⟨hPq, hQq⟩
  change q ∈ range (intermediateJoin (α := α) T j) at hPq
  rcases (intermediateJoin_range_cases (α := α) T j q).mp hPq with h0 | ⟨i, hi, hij, hqi⟩
  · obtain ⟨u, hu, huq⟩ := hQcrop hQq
    have huα : (g : Plane → Plane)^[N] (α u) ∈ range α := by
      rw [← orbitArc_apply g α N u, huq]
      exact hTα h0
    have hu1 : u = F.entry :=
      le_antisymm hu.2 (le_of_not_gt (fun hlt => F.no_earlier_parameter u hlt huα))
    exact Or.inl (huq.symm.trans (congrArg (orbitArc g α N) hu1))
  · by_cases hi' : i = j
    · subst i
      have hQj : q ∈ range (orbitArc g α (j + 1)) := hjN.symm ▸ hQr hQq
      have hmeet : q ∈ range (orbitArc g α j) ∩ range (orbitArc g α (j + 1)) := ⟨hqi, hQj⟩
      rw [orbitArc_adjacent_inter_eq hα h2] at hmeet
      exact Or.inr (hmeet.trans hEnd.symm)
    · exact False.elim (Set.disjoint_left.mp
        (orbitArc_before_return_disjoint F (i := i) (j := N) (by omega) (by omega)) hqi (hQr hQq))

private theorem initial_arc_point_nonfixed {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) {w : Plane}
    (hw : w ∈ range α) : g w ≠ w := by
  intro hf
  have he : w ∈ range α ∩ g '' range α := ⟨hw, w, hw, hf⟩
  rw [hα.2.2.2.2] at he
  rcases he.1 with hp | hp
  · change w = p at hp
    exact endpoint_ne_successor g α hα.1 ((hp ▸ hf).symm)
  · change w = g p at hp
    exact endpoint_ne_successor g α hα.1 ((g.injective (hp ▸ hf)).symm)

private theorem iterate_arc_point_nonfixed {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (i : ℕ) {w : Plane}
    (hw : w ∈ range (orbitArc g α i)) : g w ≠ w := by
  rw [orbitArc_range] at hw
  obtain ⟨q, hq, rfl⟩ := hw
  intro hf
  apply initial_arc_point_nonfixed hα hq
  apply g.injective.iterate i
  rw [← Function.iterate_succ_apply g i q, Function.iterate_succ_apply' g i q]
  exact hf

/-- Both branches give a genuine closed embedding of the ordinary
unit circle into the same actual plane, not merely a closed trace. -/
theorem actual_translation_arc_first_return_gives_jordan_curve
    {g : Plane ≃ₜ Plane} {m p : Plane} {α : Path p (g p)}
    (hα : TranslationArcAt m p α) (F : FirstArcContact g α) :
    ∃ q : Plane, ∃ L : Path q q, InjOn L (Iio (1 : I)) ∧
      (∀ w ∈ range L, g w ≠ w) ∧ ∃ J : C(Circle, Plane), IsClosedEmbedding J ∧ range J = range L := by
  by_cases h2 : g (g p) = p
  · let Q : Path (g p) p := (α.map g.continuous).cast rfl h2.symm
    obtain ⟨hL, hRange⟩ := two_cycle_simple_jordan_loop hα h2
    refine ⟨p, α.trans Q, hL, ?_, simple_loop_has_actual_jordan_curve (α.trans Q) hL⟩
    intro w hw
    rw [hRange] at hw
    rcases hw with ha | hi
    · exact initial_arc_point_nonfixed hα ha
    · exact iterate_arc_point_nonfixed hα 1 (by simpa only [orbitArc_range, Function.iterate_one] using hi)
  · obtain ⟨s, hs, _, _, hE, hL⟩ := non_two_cycle_firstContact_simple_jordan_loop hα h2 F
    let P := intermediateJoin (α := α) (initialCut F s hs) (F.iterate - 1)
    let Q := finalCut F
    let L := (P.cast rfl hE).trans Q
    refine ⟨firstContactPoint F, L, hL, ?_, simple_loop_has_actual_jordan_curve L hL⟩
    intro w hw
    change w ∈ range ((P.cast rfl hE).trans Q) at hw
    rw [Path.trans_range] at hw
    rcases hw with hp | hq
    · change w ∈ range P at hp
      rcases (intermediateJoin_range_cases (α := α) (initialCut F s hs) (F.iterate - 1) w).mp hp with
        hInitial | ⟨i, _, _, hmid⟩
      · exact initial_arc_point_nonfixed hα (cutPath_range_subset_range α s 1 hInitial)
      · exact iterate_arc_point_nonfixed hα i hmid
    · exact iterate_arc_point_nonfixed hα F.iterate
        (cutPath_range_subset_range (orbitArc g α F.iterate) 0 F.entry hq)

#print axioms intermediateJoin_range_cases
#print axioms two_cycle_simple_jordan_loop
#print axioms non_two_cycle_firstContact_simple_jordan_loop
#print axioms actual_translation_arc_first_return_gives_jordan_curve
end CannasHarness.Ch05NativeFirstContactJordanLoop
