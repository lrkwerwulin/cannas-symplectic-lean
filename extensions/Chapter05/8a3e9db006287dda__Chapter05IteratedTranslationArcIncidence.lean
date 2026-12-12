import CannasHarness.Chapter05FirstContactTranslationArc

/-! Exact incidences of all intermediate images of the genuine
translation arc. Earliest return excludes both possibly degenerate
cuts in the branch where its endpoints do not form a two-cycle. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05IteratedTranslationArcIncidence
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint
  Ch05FirstContactTranslationArc

def orbitPoint (g : Plane ≃ₜ Plane) (p : Plane) (j : ℕ) : Plane := (g : Plane → Plane)^[j] p

def orbitArc (g : Plane ≃ₜ Plane) {p : Plane} (α : Path p (g p)) (j : ℕ) :
    Path (orbitPoint g p j) (orbitPoint g p (j + 1)) :=
  α.map (g.continuous.iterate j)

@[simp] theorem orbitArc_apply (g : Plane ≃ₜ Plane) {p : Plane}
    (α : Path p (g p)) (j : ℕ) (t : I) :
    orbitArc g α j t = (g : Plane → Plane)^[j] (α t) := rfl

theorem orbitArc_injective (g : Plane ≃ₜ Plane) {p : Plane}
    (α : Path p (g p)) (hα : Injective α) (j : ℕ) :
    Injective (orbitArc g α j) := (g.injective.iterate j).comp hα

theorem orbitArc_range (g : Plane ≃ₜ Plane) {p : Plane} (α : Path p (g p)) (j : ℕ) :
    range (orbitArc g α j) = ((g : Plane → Plane)^[j]) '' range α :=
  by
    have h : (orbitArc g α j : I → Plane) =
        ((g : Plane → Plane)^[j]) ∘ (α : I → Plane) := funext fun _ => rfl
    rw [h, range_comp]

theorem endpoint_ne_successor (g : Plane ≃ₜ Plane) {p : Plane}
    (α : Path p (g p)) (hα : Injective α) : p ≠ g p := by
  intro h
  have hu : (0 : I) = 1 := hα (α.source.trans (h.trans α.target.symm))
  exact zero_ne_one (congrArg (fun t : I => (t : ℝ)) hu)

theorem adjacent_arc_inter_eq_successor {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p) :
    range α ∩ (g '' range α) = {g p} := by
  rw [hα.2.2.2.2]
  ext q
  constructor
  · rintro ⟨h | h, h' | h'⟩
    · exact False.elim (endpoint_ne_successor g α hα.1 (h.symm.trans h'))
    · exact False.elim (h2 (h'.symm.trans h))
    · exact h
    · exact h
  · intro h
    exact ⟨Or.inr h, Or.inl h⟩

private theorem orbitArc_inter_translate (g : Plane ≃ₜ Plane) {p : Plane}
    (α : Path p (g p)) (i d : ℕ) :
    range (orbitArc g α i) ∩ range (orbitArc g α (i + d)) =
      ((g : Plane → Plane)^[i]) '' (range α ∩ range (orbitArc g α d)) := by
  simp only [orbitArc_range]
  rw [Function.iterate_add, Set.image_comp, ← Set.image_inter (g.injective.iterate i)]

theorem orbitArc_adjacent_inter_eq {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p) (i : ℕ) :
    range (orbitArc g α i) ∩ range (orbitArc g α (i + 1)) = {orbitPoint g p (i + 1)} := by
  rw [orbitArc_inter_translate, orbitArc_range g α 1, Function.iterate_one,
    adjacent_arc_inter_eq_successor hα h2, Set.image_singleton]
  rw [orbitPoint, Function.iterate_succ_apply]

theorem orbitArc_before_return_disjoint {g : Plane ≃ₜ Plane} {p : Plane}
    {α : Path p (g p)} (F : FirstArcContact g α) {i j : ℕ}
    (hij : i + 2 ≤ j) (hjn : j - i < F.iterate) :
    Disjoint (range (orbitArc g α i)) (range (orbitArc g α j)) := by
  have hdiff : 2 ≤ j - i := by omega
  have hd := F.disjoint_earlier_iterate (j - i) hdiff hjn
  have hz : range α ∩ range (orbitArc g α (j - i)) = ∅ :=
    Set.disjoint_iff_inter_eq_empty.mp (by simpa only [orbitArc_range] using hd)
  have heq : j = i + (j - i) := by omega
  rw [Set.disjoint_iff_inter_eq_empty, heq, orbitArc_inter_translate, hz, image_empty]

def firstContactPoint {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    (F : FirstArcContact g α) : Plane :=
  (g : Plane → Plane)^[F.iterate] (α F.entry)

theorem firstContactPoint_mem_initial {g : Plane ≃ₜ Plane} {p : Plane} {α : Path p (g p)}
    (F : FirstArcContact g α) : firstContactPoint F ∈ range α := F.hits

private theorem early_first_and_iterated_contact_is_successor {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    (F : FirstArcContact g α) {j : ℕ} (hj : 0 < j) (hjn : j < F.iterate)
    {q : Plane} (hq : q ∈ range α) (hqj : q ∈ range (orbitArc g α j)) : q = g p := by
  by_cases h : j = 1
  · subst j
    have hqg : q ∈ g '' range α := by simpa only [orbitArc_range, Function.iterate_one] using hqj
    have hq' : q ∈ range α ∩ (g '' range α) := ⟨hq, hqg⟩
    rw [adjacent_arc_inter_eq_successor hα h2] at hq'
    exact hq'
  · have hj2 : 2 ≤ j := by omega
    exact False.elim (Set.disjoint_left.mp (F.disjoint_earlier_iterate j hj2 hjn) hq
      (orbitArc_range g α j ▸ hqj))

/-- The initial crop ends strictly after the contact's parameter on
the original arc in the non-two-cycle branch. -/
theorem firstContactPoint_ne_successor {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    (F : FirstArcContact g α) :
    firstContactPoint F ≠ g p := by
  intro h
  let j := F.iterate - 1
  have hj2 := F.iterate_ge_two
  have hj : 0 < j := by dsimp [j]; omega
  have hjn : j < F.iterate := by dsimp [j]; omega
  have hj' : j + 1 = F.iterate := by dsimp [j]; omega
  have hgp : g (orbitArc g α j F.entry) = g p := by
    rw [orbitArc_apply, ← Function.iterate_succ_apply' g j (α F.entry),
      show j.succ = F.iterate from hj']
    exact h
  have hp : p ∈ range α := ⟨0, α.source⟩
  have hpj : p ∈ range (orbitArc g α j) := ⟨F.entry, g.injective hgp⟩
  exact endpoint_ne_successor g α hα.1
    (early_first_and_iterated_contact_is_successor hα h2 F hj hjn hp hpj)

/-- The final crop has positive parameter length as well. If its
first parameter were a contact, the last earlier arc would already
meet the original arc at that very point. -/
theorem firstContact_entry_pos {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    (F : FirstArcContact g α) : (0 : I) < F.entry := by
  apply lt_of_le_of_ne F.entry.2.1
  intro hz
  let j := F.iterate - 1
  have hj2 := F.iterate_ge_two
  have hj : 0 < j := by dsimp [j]; omega
  have hjn : j < F.iterate := by dsimp [j]; omega
  have hj' : j + 1 = F.iterate := by dsimp [j]; omega
  have hpj : firstContactPoint F ∈ range (orbitArc g α j) := by
    refine ⟨1, ?_⟩
    rw [orbitArc_apply, α.target, ← Function.iterate_succ_apply g j p,
      show j.succ = F.iterate from hj']
    unfold firstContactPoint
    rw [← (show (0 : I) = F.entry from Subtype.ext hz), α.source]
  exact firstContactPoint_ne_successor hα h2 F
    (early_first_and_iterated_contact_is_successor hα h2 F hj hjn F.hits hpj)

theorem contact_crop_initial_before_one {g : Plane ≃ₜ Plane} {m p : Plane}
    {α : Path p (g p)} (hα : TranslationArcAt m p α) (h2 : g (g p) ≠ p)
    (F : FirstArcContact g α) : ∃ t : I, t < 1 ∧ α t = firstContactPoint F := by
  obtain ⟨t, h⟩ := F.hits
  refine ⟨t, lt_of_le_of_ne t.2.2 ?_, h⟩
  intro he
  exact firstContactPoint_ne_successor hα h2 F (h.symm.trans ((congrArg α he).trans α.target))

#print axioms orbitArc_adjacent_inter_eq
#print axioms orbitArc_before_return_disjoint
#print axioms firstContactPoint_ne_successor
#print axioms firstContact_entry_pos
#print axioms contact_crop_initial_before_one
end CannasHarness.Ch05IteratedTranslationArcIncidence
