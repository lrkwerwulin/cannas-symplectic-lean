import CannasHarness.CodexAIGCChapter27FiniteCentralComponents
import CannasHarness.CodexAIGCChapter27FiniteCompactChartGroups

set_option autoImplicit false
set_option warningAsError true

open Set Topology
open scoped Function

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X B κ : Type*} [TopologicalSpace X]

/-- The actual connected component represented by a quotient point of the
central fiber, embedded into the ambient space. -/
def ambientCentralComponent (h : X → B) (c : B)
    (a : ConnectedComponents ↥(h ⁻¹' {c})) : Set X :=
  (Subtype.val : ↥(h ⁻¹' {c}) → X) '' (ConnectedComponents.mk ⁻¹' {a})

theorem ambientCentralComponent_mk (h : X → B) (c : B)
    (x : ↥(h ⁻¹' {c})) :
    ambientCentralComponent h c (ConnectedComponents.mk x) =
      (Subtype.val : ↥(h ⁻¹' {c}) → X) '' connectedComponent x := by
  unfold ambientCentralComponent
  congr 1
  ext y
  exact ConnectedComponents.coe_eq_coe'

theorem isPreconnected_ambientCentralComponent (h : X → B) (c : B)
    (a : ConnectedComponents ↥(h ⁻¹' {c})) :
    IsPreconnected (ambientCentralComponent h c a) := by
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
  rw [ambientCentralComponent_mk]
  exact isPreconnected_connectedComponent.image _ continuous_subtype_val.continuousOn

/-- A compact central fiber with an open preconnected cover admits actual
finite chart groups indexed by its genuine components. Within a supplied
shrinking chart family these groups can be made pairwise disjoint. -/
theorem finite_actual_central_chart_groups [T2Space X] [CompactSpace X] [TopologicalSpace B] [T2Space B]
    (h : X → B) (hh : Continuous h) (c : B)
    (hl : ∀ x : ↥(h ⁻¹' {c}), ∃ W : Set ↥(h ⁻¹' {c}),
      IsOpen W ∧ x ∈ W ∧ IsPreconnected W)
    (U : κ → Set X) (hU : ∀ j, IsOpen (U j))
    (hshrink : ∀ x ∈ h ⁻¹' {c}, ∀ V : Set X, IsOpen V → x ∈ V →
      ∃ j, x ∈ U j ∧ U j ⊆ V) :
    Finite (ConnectedComponents ↥(h ⁻¹' {c})) ∧
      ∃ I : ConnectedComponents ↥(h ⁻¹' {c}) → Finset κ,
        (∀ a, ambientCentralComponent h c a ⊆ ⋃ j ∈ I a, U j) ∧
        (∀ a j, j ∈ I a → (ambientCentralComponent h c a ∩ U j).Nonempty) ∧
        Pairwise (Disjoint on (fun a ↦ ⋃ j ∈ I a, U j)) ∧
        (h ⁻¹' {c} ⊆ ⋃ a, ⋃ j ∈ I a, U j) := by
  classical
  have hcompact : IsCompact (h ⁻¹' {c}) := (isClosed_singleton.preimage hh).isCompact
  letI : CompactSpace ↥(h ⁻¹' {c}) := isCompact_iff_compactSpace.mp hcompact
  obtain ⟨hfinite, hclopen⟩ := finite_clopen_components_of_open_preconnected_cover hl
  letI : Finite (ConnectedComponents ↥(h ⁻¹' {c})) := hfinite
  let C := ambientCentralComponent h c
  have hc : ∀ a, IsCompact (C a) := by
    intro a
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe a
    change IsCompact (ambientCentralComponent h c (ConnectedComponents.mk x))
    rw [ambientCentralComponent_mk]
    exact (hclopen x).1.isCompact.image continuous_subtype_val
  have hd : Pairwise (Disjoint on C) := by
    intro a b hab
    refine Set.disjoint_left.mpr ?_
    rintro z ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have he' : y = x := Subtype.ext he
    have hxa : ConnectedComponents.mk x = a := hx
    have hyb : ConnectedComponents.mk y = b := hy
    exact hab (hxa.symm.trans (he' ▸ hyb))
  have hb : ∀ a x, x ∈ C a → ∀ V : Set X, IsOpen V → x ∈ V →
      ∃ j, x ∈ U j ∧ U j ⊆ V := by
    rintro a x ⟨z, _, rfl⟩
    exact hshrink z.val z.property
  obtain ⟨I, hI, hmeet, hsep⟩ := finite_disjoint_compact_chart_groups C hc hd U hU hb
  refine ⟨hfinite, I, hI, hmeet, hsep, ?_⟩
  intro x hx
  let a := ConnectedComponents.mk (⟨x, hx⟩ : ↥(h ⁻¹' {c}))
  exact mem_iUnion.mpr ⟨a, hI a ⟨⟨x, hx⟩, rfl, rfl⟩⟩

end CannasHarness.Smooth.Ch27CriticalHeight
