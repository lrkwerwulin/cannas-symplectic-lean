import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Topology.OpenPartialHomeomorph.Composition

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27ManifoldSignedChart

variable {M X Y : Type*} [TopologicalSpace M] [TopologicalSpace X] [TopologicalSpace Y]

/-- Lift a normal form in genuine local coordinates to the actual chart
on the manifold. The inverse remains in the original chart's target so
the height equality is evaluated on the genuine representative. -/
theorem exists_height_chart_of_coordinate_height (h : M → ℝ)
    (c : OpenPartialHomeomorph M X) {x : M} (hx : x ∈ c.source)
    (a : OpenPartialHomeomorph X Y) (ha : c x ∈ a.source) {y₀ : Y} (hay : a (c x) = y₀)
    (Q : Y → ℝ)
    (hheight : ∀ y ∈ a.target, (h ∘ c.symm) (a.symm y) - (h ∘ c.symm) (c x) = Q y) :
    ∃ b : OpenPartialHomeomorph M Y, x ∈ b.source ∧ y₀ ∈ b.target ∧
      b x = y₀ ∧ b.symm y₀ = x ∧ (∀ y ∈ b.target, h (b.symm y) - h x = Q y) := by
  let b := c.trans a
  have hs : x ∈ b.source := by
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨hx,ha⟩
  have hy : b x = y₀ := hay
  have ht : y₀ ∈ b.target := hy ▸ b.mapsTo hs
  refine ⟨b,hs,ht,hy,hy ▸ b.left_inv hs,?_⟩
  intro y hyt
  have hya : y ∈ a.target := by
    rw [OpenPartialHomeomorph.trans_target] at hyt
    exact hyt.1
  have he := hheight y hya
  change h (c.symm (a.symm y)) - h (c.symm (c x)) = Q y at he
  change h (c.symm (a.symm y)) - h x = Q y
  simpa only [c.left_inv hx] using he

end CannasHarness.Smooth.Ch27ManifoldSignedChart
