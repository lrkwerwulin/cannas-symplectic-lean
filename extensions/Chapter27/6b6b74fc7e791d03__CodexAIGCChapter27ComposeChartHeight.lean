import CannasHarness.CodexAIGCChapter27AnchoredQuadraticChart
import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option autoImplicit false
open Set
namespace CannasHarness.Smooth.Ch27ComposeChartHeight
open Ch27AnchoredQuadraticChart
variable {X E V : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedAddCommGroup V]

/-- Compose the certified product-coordinate normal form with the actual
flattening, preserving true source/target membership and the inverse center. -/
theorem compose_anchored_height (f : X → ℝ) (k : OpenPartialHomeomorph X (E × V))
    {x : X} (hx : x ∈ k.source) {u : E} (hu : k x = (u,0)) (Q : V → ℝ)
    (e : AnchoredChart (f ∘ k.symm) Q u k.target)
    (height : ∀ y ∈ e.toChart.target, f (k.symm (e.toChart.symm y)) -
      f (k.symm (u,0)) = Q y.2) :
    ∃ a : OpenPartialHomeomorph X (E × V),
      x ∈ a.source ∧ (u,0) ∈ a.target ∧ a x = (u,0) ∧ a.symm (u,0) = x ∧
      (∀ y ∈ a.target, f (a.symm y) - f x = Q y.2) := by
  have hki : k.symm (u,0) = x := by rw [← hu]; exact k.left_inv hx
  have hzero : e.toChart (u,0) = (u,0) := e.zero_fixed u
  let a := k.trans e.toChart
  have hs : x ∈ a.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx, by simpa only [mem_preimage, hu] using e.center_source⟩
  have ht : (u,0) ∈ a.target := by
    rw [OpenPartialHomeomorph.trans_target]
    exact ⟨e.center_target, e.source_subset (e.toChart.symm.mapsTo e.center_target)⟩
  have ha : a x = (u,0) := by change e.toChart (k x) = _; rw [hu, hzero]
  refine ⟨a, hs, ht, ha, ha ▸ a.left_inv hs, ?_⟩
  intro y hy
  have hye : y ∈ e.toChart.target := by
    rw [OpenPartialHomeomorph.trans_target] at hy
    exact hy.1
  change f (k.symm (e.toChart.symm y)) - f x = Q y.2
  rw [← hki]
  exact height y hye

end CannasHarness.Smooth.Ch27ComposeChartHeight
