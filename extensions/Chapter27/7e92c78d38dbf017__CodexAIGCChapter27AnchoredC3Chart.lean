import CannasHarness.CodexAIGCChapter27AnchoredSmoothData
import CannasHarness.CodexAIGCChapter27AnchoredFiniteChart

set_option autoImplicit false
set_option maxSynthPendingDepth 4
open Set Filter
open scoped Topology ContDiff
namespace CannasHarness.Smooth.Ch27AnchoredC3Chart
open Ch27SymmetricDualForms Ch27CoordinateNormalDerivatives Ch27CoordinateNormalHessian
open Ch27AnchoredQuadraticChart Ch27AnchoredSmoothData Ch27AnchoredFiniteChart
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [FiniteDimensional ℝ V]

/-- Centered, fiber-preserving topological normal form for a true C³ product chart. -/
theorem exists_anchored_chart_of_C3
    (f : E × V → ℝ) (u : E) {S : Set (E × V)} (hS : S ∈ 𝓝 (u,0))
    (hf : ContDiffAt ℝ 3 f (u,0)) (hc : CriticalZeroSlice f u)
    (hn : NormalNondegenerate (normalHessian f (u,0) : Form V)) :
    Nonempty (AnchoredChart f (halfQuadratic (normalHessian f (u,0) : Form V)) u S) := by
  obtain ⟨r,L,hr,hL,hs,hdata⟩ := exists_normalTaylorInputs_of_C3 f u hS hf hc
  obtain ⟨e⟩ := exists_anchored_finite_chart f (normalDifferential f) (normalHessian f)
    u r L hr hL hn hdata
  exact e.mono hs

omit [CompleteSpace E] [CompleteSpace V] [FiniteDimensional ℝ V] in
theorem halfQuadratic_normalHessian_apply {f : E × V → ℝ} {u : E}
    (hf : ContDiffAt ℝ 2 f (u,0)) (z : V) :
    halfQuadratic (normalHessian f (u,0) : Form V) z =
      (2⁻¹ : ℝ) * fderiv ℝ (fderiv ℝ f) (u,0) (0,z) (0,z) := by
  rw [halfQuadratic, coe_normalHessian hf, normalBilinear_apply]

end CannasHarness.Smooth.Ch27AnchoredC3Chart
