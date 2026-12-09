import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

set_option autoImplicit false
set_option warningAsError true
open Set

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X : Type*} [TopologicalSpace X]

def signedBand (c δ : ℝ) (right : Bool) : Set ℝ :=
  if right then Ioo c (c+δ) else Ioo (c-δ) c

def heightSide (c : ℝ) (right : Bool) : Set ℝ :=
  if right then Ioi c else Iio c

theorem signedBand_subset_heightSide (c δ : ℝ) (right : Bool) :
    signedBand c δ right ⊆ heightSide c right := by
  cases right
  · exact fun _ ht ↦ ht.2
  · exact fun _ ht ↦ ht.1

theorem signedBand_nonempty {c δ : ℝ} (hδ : 0 < δ) (right : Bool) :
    (signedBand c δ right).Nonempty := by
  cases right
  · exact ⟨c-δ/2,by change c-δ < c-δ/2 ∧ c-δ/2 < c; constructor <;> linarith⟩
  · exact ⟨c+δ/2,by change c < c+δ/2 ∧ c+δ/2 < c+δ; constructor <;> linarith⟩

/-- Intrinsic presence of a height side at a point: every neighborhood
contains points at every sufficiently close height on that side. -/
def SidePresent (h : X → ℝ) (x : X) (right : Bool) : Prop :=
  ∀ U : Set X, IsOpen U → x ∈ U →
    ∃ δ > 0, signedBand (h x) δ right ⊆ h '' U

/-- The same intrinsic side is absent when a neighborhood misses it entirely. -/
def SideAbsent (h : X → ℝ) (x : X) (right : Bool) : Prop :=
  ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Disjoint (h '' U) (heightSide (h x) right)

theorem sideAbsent_not_sidePresent {h : X → ℝ} {x : X} {right : Bool}
    (habs : SideAbsent h x right) : ¬ SidePresent h x right := by
  rintro hpre
  obtain ⟨U,hU,hx,hd⟩ := habs
  obtain ⟨δ,hδ,hs⟩ := hpre U hU hx
  obtain ⟨t,ht⟩ := signedBand_nonempty (c := h x) hδ right
  exact Set.disjoint_left.mp hd (hs ht) (signedBand_subset_heightSide _ _ _ ht)

/-- A chart-basis criterion. Basis boxes may be smaller than the given
neighborhood, so intrinsic side presence needs no a priori overlap hypothesis. -/
theorem sidePresent_of_refined_chart_basis {h : X → ℝ} {x : X} {right : Bool}
    (basis : ∀ U : Set X, IsOpen U → x ∈ U →
      ∃ V : Set X, V ⊆ U ∧ ∃ δ > 0, signedBand (h x) δ right ⊆ h '' V) :
    SidePresent h x right := by
  intro U hU hx
  obtain ⟨V,hVU,δ,hδ,hV⟩ := basis U hU hx
  exact ⟨δ,hδ,hV.trans (image_mono hVU)⟩

/-- A central overlap persists on the side intrinsic at its witness. -/
theorem overlap_has_slices_of_sidePresent {h : X → ℝ} {x : X} {a b : Set X}
    {right : Bool} (hpre : SidePresent h x right)
    (ha : IsOpen a) (hb : IsOpen b) (hx : x ∈ a ∩ b) :
    ∃ δ > 0, ∀ t ∈ signedBand (h x) δ right,
      ∃ y ∈ a ∩ b, h y = t := by
  obtain ⟨δ,hδ,hAB⟩ := hpre (a ∩ b) (ha.inter hb) hx
  exact ⟨δ,hδ,fun _ ht ↦ hAB ht⟩

end CannasHarness.Smooth.Ch27CriticalHeight
