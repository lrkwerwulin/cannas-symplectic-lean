import CannasHarness.CodexAIGCChapter27FiniteCriticalOverlap

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace Relation

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X : Type*} [TopologicalSpace X]

def chartFiberSlice {h : X → ℝ} (U : Opens X) (t : ℝ) : Set X :=
  {y | y ∈ U ∧ h y = t}

/-- Given connected individual chart slices and a connected central overlap
graph, the nearby union is connected on each intrinsically supported side.
No saturation or component exhaustion is assumed or concluded. -/
theorem exists_concentrated_finite_union {ι : Type*} [Fintype ι] [Nonempty ι] {h : X → ℝ} {c : ℝ}
    (U : ι → Opens X) (H : HasSideClassifyingCover h c)
    {C : Set (CentralFiber h c)} (hC : IsPreconnected C)
    {x₀ : CentralFiber h c} (hx₀ : x₀ ∈ C) (right : Bool) (hs : SidePresent h x₀.val right)
    (hgraph : ∀ i j, ReflTransGen (centralOverlap U C) i j)
    {ε : ℝ} (hε : 0 < ε) (hslices : ∀ t ∈ signedBand c ε right, ∀ i,
      IsConnected (chartFiberSlice (h := h) (U i) t)) :
    ∃ δ > 0, ∀ t ∈ signedBand c δ right,
      IsConnected (⋃ i, chartFiberSlice (h := h) (U i) t) := by
  obtain ⟨r,hr,hover⟩ := exists_uniform_nearbyOverlap U H hC hx₀ right hs
  refine ⟨min r ε,lt_min hr hε,?_⟩
  intro t ht
  have band (d : ℝ) (hd : min r ε ≤ d) : t ∈ signedBand c d right := by
    cases right
    · exact ⟨lt_of_le_of_lt (sub_le_sub_left hd _) ht.1,ht.2⟩
    · exact ⟨ht.1,lt_of_lt_of_le ht.2 (add_le_add_right hd _)⟩
  apply IsConnected.iUnion_of_reflTransGen
    (hslices t (band ε (min_le_right _ _)))
  intro i j
  have lift {a b : ι} (e : centralOverlap U C a b) :
      (chartFiberSlice (h := h) (U a) t ∩ chartFiberSlice (h := h) (U b) t).Nonempty := by
    obtain ⟨y,hy₁,hy₂,hyt⟩ := hover a b e t (band r (min_le_left _ _))
    exact ⟨y,⟨hy₁,hyt⟩,⟨hy₂,hyt⟩⟩
  induction hgraph i j with
  | refl => exact .refl
  | tail _ e ih => exact ih.tail (lift e)

end CannasHarness.Smooth.Ch27CriticalHeight
