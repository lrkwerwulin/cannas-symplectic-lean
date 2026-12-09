import CannasHarness.CodexAIGCChapter27CriticalSlicePullback
import CannasHarness.CodexAIGCChapter27ChartDerivativeEquivalence
import CannasHarness.CodexAIGCChapter27TransformedNormal
import CannasHarness.CodexAIGCChapter27ComposeChartHeight
import CannasHarness.CodexAIGCChapter27CenteredHeight

set_option autoImplicit false
open Filter
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch27FlattenedNormalForm
open Ch27CenteredHeight Ch27CoordinateNormalHessian Ch27SymmetricDualForms
open Ch27CriticalSlicePullback Ch27ComposeChartHeight Ch27ChartDerivativeEquivalence
open Ch27TransformedNormal Ch27AnchoredFiniteChart
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]

/-- Full local topological normal form from a genuine smooth critical-slice
flattening of the correct dimension. No choice of complementary subspace
is required to coincide with the inverse chart's vertical derivative. -/
theorem exists_normal_form_of_flattening (f : X → ℝ) (k : OpenPartialHomeomorph X (E × V))
    {x : X} (hx : x ∈ k.source) {u : E} (hu : k x = (u,0))
    (hf : ContDiffAt ℝ 3 f x) (hk : DifferentiableAt ℝ k x)
    (hi : ContDiffAt ℝ 3 k.symm (u,0))
    (hc : ∀ᶠ b in 𝓝 u, fderiv ℝ f (k.symm (b,0)) = 0)
    (hdim : Module.finrank ℝ (LinearMap.ker (fderiv ℝ (fderiv ℝ f) x).toLinearMap)
       = Module.finrank ℝ E) :
    ∃ a : OpenPartialHomeomorph X (E × V),
      x ∈ a.source ∧ (u,0) ∈ a.target ∧ a x = (u,0) ∧ a.symm (u,0) = x ∧
        (∀ y ∈ a.target, f (a.symm y) - f x =
          halfQuadratic (normalHessian (f ∘ k.symm) (u,0) : Form V) y.2) := by
  have hix : k.symm (u,0) = x := by rw [← hu]; exact k.left_inv hx
  have hit : (u,0) ∈ k.target := hu ▸ k.mapsTo hx
  have hf' : ContDiffAt ℝ 3 f (k.symm (u,0)) := by rw [hix]; exact hf
  have hi₂ := hi.of_le (m := 2) (by norm_num)
  have hf₂ := hf'.of_le (m := 2) (by norm_num)
  have hd : DifferentiableAt ℝ k.symm (k x) := by rw [hu]; exact hi.differentiableAt (by norm_num)
  let D := inverseChartDerivative k hx hk hd
  have hD : ∀ z, D z = fderiv ℝ k.symm (u,0) z := by
    intro z
    rw [← hu]
    rfl
  have hh := transported_normal_nondegenerate f k.symm u hi₂ hf₂ hc D hD (by rw [hix]; exact hdim)
  obtain ⟨a,ha⟩ := exists_anchored_center_height_chart (f ∘ k.symm) u
    (k.open_target.mem_nhds hit) (hf'.comp _ hi) (eventually_critical_comp_zero_slice f k.symm u hi₂ hf₂ hc) hh
  exact compose_anchored_height f k hx hu _ a ha

end CannasHarness.Smooth.Ch27FlattenedNormalForm
