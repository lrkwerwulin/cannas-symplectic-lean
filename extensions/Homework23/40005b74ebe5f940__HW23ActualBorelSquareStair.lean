import CannasHarness.HW23ActualBorelSquareCell

/-! HW23(2c) footnote 20: literal square-staircase sets and the closed
pasting step for the actual Borel chart lift. Repeated cuts are allowed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 430000

noncomputable section
open Set Function Topology Bundle
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelSquareStair

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualStockBorelBundle
open CannasHarness.Smooth.HW23ActualBorelSquareCell

/-- The bottom and left of the entire genuine unit square remain fixed. -/
abbrev squareGlobalEntry : Set (I × I) := squareClockEntry 0 1 0 1

/-- The completed lower strip, the completed prefix of the current row,
and the two globally prescribed sides. -/
def squareClockStair (a c d : I) : Set (I × I) :=
  ((univ : Set I) ×ˢ Iic c) ∪ ((Iic a ×ˢ Icc c d) ∪ squareGlobalEntry)

private theorem mem_clockFull (t : I) : t ∈ Icc (0 : I) 1 := t.property

theorem squareClockStair_closed (a c d : I) : IsClosed (squareClockStair a c d) :=
  (isClosed_univ.prod isClosed_Iic).union
    ((isClosed_Iic.prod isClosed_Icc).union (squareClockEntry_closed 0 1 0 1))

/-- The new cell meets the already lifted set in exactly its two entry sides.
This includes a repeated horizontal or vertical cut. -/
theorem squareClockStair_inter_cell {a b c d : I} (hab : a ≤ b) (hcd : c ≤ d) :
    squareClockStair a c d ∩ squareClockCell a b c d = squareClockEntry a b c d := by
  ext z
  rcases z with ⟨x,y⟩
  constructor
  · rintro ⟨hs,hcell⟩
    rcases hs with h | (h | h)
    · exact Or.inl ⟨hcell.1,mem_singleton_iff.mpr (le_antisymm h.2 hcell.2.1)⟩
    · exact Or.inr ⟨mem_singleton_iff.mpr (le_antisymm h.1 hcell.1.1),hcell.2⟩
    · rcases h with h | h
      · have hy : y = (0 : I) := mem_singleton_iff.mp h.2
        have hle : y ≤ c := by rw [hy]; exact (mem_clockFull c).1
        exact Or.inl ⟨hcell.1,mem_singleton_iff.mpr (le_antisymm hle hcell.2.1)⟩
      · have hx : x = (0 : I) := mem_singleton_iff.mp h.1
        have hle : x ≤ a := by rw [hx]; exact (mem_clockFull a).1
        exact Or.inr ⟨mem_singleton_iff.mpr (le_antisymm hle hcell.1.1),hcell.2⟩
  · intro h
    have hc := squareClockEntry_subset_cell hab hcd h
    refine ⟨?_,hc⟩
    rcases h with h | h
    · have hy : y = c := mem_singleton_iff.mp h.2
      exact Or.inl ⟨mem_univ x,hy.le⟩
    · have hx : x = a := mem_singleton_iff.mp h.1
      exact Or.inr (Or.inl ⟨hx.le,h.2⟩)

/-- Attaching the actual next cell advances the row prefix by its literal cut b. -/
theorem squareClockStair_union_cell {a b c d : I} (hab : a ≤ b) :
    squareClockStair a c d ∪ squareClockCell a b c d = squareClockStair b c d := by
  ext z
  rcases z with ⟨x,y⟩
  constructor
  · rintro (h | h)
    · rcases h with h | (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨h.1.trans hab,h.2⟩)
      · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨h.1.2,h.2⟩)
  · rintro (h | (h | h))
    · exact Or.inl (Or.inl h)
    · by_cases hx : x ≤ a
      · exact Or.inl (Or.inr (Or.inl ⟨hx,h.2⟩))
      · exact Or.inr ⟨⟨le_of_not_ge hx,h.1⟩,h.2⟩
    · exact Or.inl (Or.inr (Or.inr h))

theorem squareClockStair_subset_next {a b c d : I} (hab : a ≤ b) :
    squareClockStair a c d ⊆ squareClockStair b c d := by
  rw [← squareClockStair_union_cell (c := c) (d := d) hab]
  exact subset_union_left

/-- Initial staircase equals the two initially prescribed sides. -/
theorem squareClockStair_start (d : I) : squareClockStair 0 0 d = squareGlobalEntry := by
  ext z
  rcases z with ⟨x,y⟩
  constructor
  · rintro (h | (h | h))
    · exact Or.inl ⟨mem_clockFull x,
        mem_singleton_iff.mpr (le_antisymm h.2 (mem_clockFull y).1)⟩
    · exact Or.inr ⟨mem_singleton_iff.mpr (le_antisymm h.1 (mem_clockFull x).1),mem_clockFull y⟩
    · exact h
  · intro h
    exact Or.inr (Or.inr h)

/-- A completed row is exactly the initial staircase of the next row, since
the globally prescribed left side was retained. -/
theorem squareClockStair_next_row {c d e : I} (hcd : c ≤ d) :
    squareClockStair 1 c d = squareClockStair 0 d e := by
  ext z
  rcases z with ⟨x,y⟩
  constructor
  · rintro (h | (h | h))
    · exact Or.inl ⟨h.1,h.2.trans hcd⟩
    · exact Or.inl ⟨mem_univ x,h.2.2⟩
    · exact Or.inr (Or.inr h)
  · rintro (h | (h | h))
    · by_cases hy : y ≤ c
      · exact Or.inl ⟨mem_univ x,hy⟩
      · exact Or.inr (Or.inl ⟨(mem_clockFull x).2,⟨le_of_not_ge hy,h.2⟩⟩)
    · have hx : x = (0 : I) := le_antisymm h.1 (mem_clockFull x).1
      exact Or.inr (Or.inr (Or.inr ⟨mem_singleton_iff.mpr hx,mem_clockFull y⟩))
    · exact Or.inr (Or.inr h)

theorem squareClockStair_finished (a d : I) : squareClockStair a 1 d = univ :=
  eq_univ_of_forall fun z ↦ Or.inl ⟨mem_univ _, (mem_clockFull z.2).2⟩

section ClosedPaste

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] {S T : Set X}

def squareClosedSubsetIncl (h : S ⊆ T) : C(S,T) :=
  ⟨fun x ↦ ⟨x.val,h x.property⟩, continuous_subtype_val.subtype_mk _⟩

private def squareClosedPasteFun (f : C(S,Z)) (g : C(T,Z)) (z : ↥(S ∪ T)) : Z := by
  classical
  exact if h : z.val ∈ S then f ⟨z.val,h⟩ else g ⟨z.val,z.property.resolve_left h⟩

private theorem squareClosedPasteFun_left (f : C(S,Z)) (g : C(T,Z))
    (z : ↥(S ∪ T)) (hz : z.val ∈ S) :
    squareClosedPasteFun f g z = f ⟨z.val,hz⟩ := by
  classical
  exact dif_pos hz

private theorem squareClosedPasteFun_right (f : C(S,Z)) (g : C(T,Z))
    (h : ∀ x : ↥(S ∩ T), f ⟨x.val,x.property.1⟩ = g ⟨x.val,x.property.2⟩)
    (z : ↥(S ∪ T)) (hz : z.val ∈ T) :
    squareClosedPasteFun f g z = g ⟨z.val,hz⟩ := by
  classical
  unfold squareClosedPasteFun
  split_ifs with hs
  · exact h ⟨z.val,⟨hs,hz⟩⟩
  · rfl

/-- Pasting continuous maps on genuine closed subspace subtypes which agree on
their literal intersection. The result has the original union subspace topology. -/
def squareClosedPaste (hS : IsClosed S) (hT : IsClosed T) (f : C(S,Z)) (g : C(T,Z))
    (h : ∀ x : ↥(S ∩ T), f ⟨x.val,x.property.1⟩ = g ⟨x.val,x.property.2⟩) : C(↥(S ∪ T),Z) := by
  let U : Set (↥(S ∪ T)) := Subtype.val ⁻¹' S
  let V : Set (↥(S ∪ T)) := Subtype.val ⁻¹' T
  have hU : IsClosed U := hS.preimage continuous_subtype_val
  have hV : IsClosed V := hT.preimage continuous_subtype_val
  have hUf : ContinuousOn (squareClosedPasteFun f g) U := by
    apply continuousOn_iff_continuous_restrict.mpr
    have hi : Continuous (fun x : U ↦ (⟨x.val.val,x.property⟩ : S)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (f.continuous.comp hi).congr
      fun x ↦ (squareClosedPasteFun_left f g x.val x.property).symm
  have hVg : ContinuousOn (squareClosedPasteFun f g) V := by
    apply continuousOn_iff_continuous_restrict.mpr
    have hi : Continuous (fun x : V ↦ (⟨x.val.val,x.property⟩ : T)) :=
      (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    exact (g.continuous.comp hi).congr
      fun x ↦ (squareClosedPasteFun_right f g h x.val x.property).symm
  have hUV : U ∪ V = univ := eq_univ_of_forall (fun x ↦ x.property)
  have hc := hUf.union_of_isClosed hVg hU hV
  rw [hUV,continuousOn_univ] at hc
  exact ⟨squareClosedPasteFun f g,hc⟩

theorem squareClosedPaste_left (hS : IsClosed S) (hT : IsClosed T) (f : C(S,Z)) (g : C(T,Z))
    (h : ∀ x : ↥(S ∩ T), f ⟨x.val,x.property.1⟩ = g ⟨x.val,x.property.2⟩)
    (z : ↥(S ∪ T)) (hz : z.val ∈ S) :
    squareClosedPaste hS hT f g h z = f ⟨z.val,hz⟩ :=
  squareClosedPasteFun_left f g z hz

theorem squareClosedPaste_right (hS : IsClosed S) (hT : IsClosed T) (f : C(S,Z)) (g : C(T,Z))
    (h : ∀ x : ↥(S ∩ T), f ⟨x.val,x.property.1⟩ = g ⟨x.val,x.property.2⟩)
    (z : ↥(S ∪ T)) (hz : z.val ∈ T) :
    squareClosedPaste hS hT f g h z = g ⟨z.val,hz⟩ :=
  squareClosedPasteFun_right f g h z hz

end ClosedPaste

section Advance

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {p : Z → B} {a b c d : I}

/-- One actual closed staircase advance, matching the entire preceding domain
and retaining the exact base at every point, not just its corners. -/
theorem squareClockStair_advance (T : Trivialization F p) (hab : a ≤ b) (hcd : c ≤ d)
    (H : C(I × I,B)) (L : C(squareClockStair a c d,Z))
    (hL : ∀ z, p (L z) = H z.val)
    (hH : ∀ z : squareClockCell a b c d, H z.val ∈ T.baseSet) :
    ∃ M : C(squareClockStair b c d,Z), (∀ z, p (M z) = H z.val) ∧
      M.comp (squareClosedSubsetIncl (squareClockStair_subset_next hab)) = L := by
  let S := squareClockStair a c d
  let R := squareClockCell a b c d
  let Q := squareClockEntry a b c d
  have hSR : S ∩ R = Q := squareClockStair_inter_cell hab hcd
  have hQS : Q ⊆ S := by rw [← hSR]; exact inter_subset_left
  let Hc : C(R,B) := H.comp ⟨Subtype.val,continuous_subtype_val⟩
  let Le : C(Q,Z) := L.comp (squareClosedSubsetIncl hQS)
  have hLe (z : Q) : p (Le z) = Hc (squareClockEntryIncl hab hcd z) :=
    hL (squareClosedSubsetIncl hQS z)
  let K := squareClockChartExtend T hab hcd Hc Le hH hLe
  have hK (z : R) : p (K z) = H z.val :=
    squareClockChartExtend_projection T hab hcd Hc Le hH hLe z
  have hmatch (z : ↥(S ∩ R)) : L ⟨z.val,z.property.1⟩ = K ⟨z.val,z.property.2⟩ := by
    let x : Q := ⟨z.val,hSR ▸ z.property⟩
    exact (squareClockChartExtend_entry T hab hcd Hc Le hH hLe x).symm
  let N := squareClosedPaste (squareClockStair_closed a c d) (squareClockCell_closed a b c d)
    L K hmatch
  have hn : squareClockStair b c d ⊆ S ∪ R := (squareClockStair_union_cell hab).symm.subset
  refine ⟨N.comp (squareClosedSubsetIncl hn),?_,?_⟩
  · intro z
    let w : ↥(S ∪ R) := squareClosedSubsetIncl hn z
    change p (N w) = H z.val
    rcases w.property with hl | hr
    · exact (congrArg p (squareClosedPaste_left (squareClockStair_closed a c d) (squareClockCell_closed a b c d) L K hmatch w hl)).trans (hL ⟨w.val,hl⟩)
    · exact (congrArg p (squareClosedPaste_right (squareClockStair_closed a c d) (squareClockCell_closed a b c d) L K hmatch w hr)).trans (hK ⟨w.val,hr⟩)
  · ext z
    let w : ↥(S ∪ R) := ⟨z.val,Or.inl z.property⟩
    exact squareClosedPaste_left (squareClockStair_closed a c d) (squareClockCell_closed a b c d) L K hmatch w z.property

end Advance

section Actual

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]
  {a b c d : I} {U : Set (OrbitSpace G P)}

theorem actualBorel_squareClockStair_advance (T : PrincipalOpenCoordinates G P U)
    (hab : a ≤ b) (hcd : c ≤ d)
    (H : C(I × I,OrbitSpace G P))
    (L : C(squareClockStair a c d,BorelSpace G P E))
    (hL : ∀ z, borelProjection G P E (L z) = H z.val)
    (hH : ∀ z : squareClockCell a b c d, H z.val ∈ U) :
    ∃ M : C(squareClockStair b c d,BorelSpace G P E),
      (∀ z, borelProjection G P E (M z) = H z.val) ∧
      M.comp (squareClosedSubsetIncl (squareClockStair_subset_next hab)) = L :=
  squareClockStair_advance (actualBorelTrivialization G P E T) hab hcd H L hL hH

end Actual

#print axioms squareClockStair_closed
#print axioms squareClockStair_inter_cell
#print axioms squareClockStair_union_cell
#print axioms squareClockStair_start
#print axioms squareClockStair_next_row
#print axioms squareClockStair_finished
#print axioms squareClosedPaste
#print axioms squareClockStair_advance
#print axioms actualBorel_squareClockStair_advance
end CannasHarness.Smooth.HW23ActualBorelSquareStair
