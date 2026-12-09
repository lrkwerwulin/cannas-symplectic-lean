import CannasHarness.CodexAIGCChapter27ComponentHeightSides
import CannasHarness.CodexAIGCChapter27CentralLevelSideConstant

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace
open CannasHarness.Smooth.Ch27CriticalHeight

namespace CannasHarness.Smooth.Ch27QuadraticSlice

variable {X : Type*} [TopologicalSpace X]

/-- Each actual open chart has a common signed support on its central slice. -/
def HeightSideProfile (h : X → ℝ) (c : ℝ) (U : Opens X) : Prop :=
  ∃ s : Bool → Prop, ∀ (x : CentralFiber h c), x.val ∈ U →
    ∀ right, SidePresent h x.val right ↔ s right

theorem CriticalChart.heightSideProfile {E F P : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace P]
    {h : X → ℝ} {U : Opens X} {rp rm c : ℝ}
    (A : CriticalChart (E := E) (F := F) (P := P) h U rp rm c)
    (hrp : 0 < rp) (hrm : 0 < rm)
    (he : Subsingleton E ∨ 1 < Module.rank ℝ E)
    (hf : Subsingleton F ∨ 1 < Module.rank ℝ F) : HeightSideProfile h c U :=
  ⟨fun right ↦ if right then 1 < Module.rank ℝ E else 1 < Module.rank ℝ F,
    fun x hx right ↦ A.sidePresent_iff_at_centralLevel
      ⟨x.val,hx⟩ x.property hrp hrm he hf right⟩

/-- If a central point admits an actual two-sided local section through
it, then its neighborhood profile has both sides. In applications
these sections are supplied by the actual regular local product. -/
theorem heightSideProfile_of_twoSidedSections {h : X → ℝ} {c : ℝ} {U : Opens X}
    (hs : ∀ x : CentralFiber h c, x.val ∈ U →
      ∃ δ > 0, ∃ f : Ioo (c-δ) (c+δ) → X, Continuous f ∧
        (∀ t, h (f t) = t.val) ∧ ∀ t, t.val = c → f t = x.val) :
    HeightSideProfile h c U := by
  use fun _ ↦ True
  intro x hx b
  refine ⟨fun _ ↦ trivial,fun _ ↦ ?_⟩
  obtain ⟨δ,hδ,f,hf,hsec,hbase⟩ := hs x hx
  let z : Ioo (c-δ) (c+δ) := ⟨c,by constructor <;> linarith only [hδ]⟩
  refine sidePresent_of_continuous_section z x.property.symm f hf (hbase z rfl) hsec b hδ ?_
  rw [x.property]
  intro t ht
  cases b
  · exact ⟨ht.1,lt_trans ht.2 (by linarith only [hδ])⟩
  · exact ⟨lt_trans (by linarith only [hδ]) ht.1,ht.2⟩

theorem hasSideClassifyingCover_of_openProfiles {ι : Type*} {h : X → ℝ} {c : ℝ}
    (U : ι → Opens X) (H : ∀ i, HeightSideProfile h c (U i))
    (hcover : ∀ x : CentralFiber h c, ∃ i, x.val ∈ U i) :
    HasSideClassifyingCover h c := by
  intro x
  obtain ⟨i,hi⟩ := hcover x
  exact ⟨U i,hi,H i⟩

end CannasHarness.Smooth.Ch27QuadraticSlice
