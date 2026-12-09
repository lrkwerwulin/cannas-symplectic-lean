import CannasHarness.CodexAIGCChapter27ReparametrizeHeight
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option autoImplicit false
namespace CannasHarness.Smooth.Ch27SignedChartTransfer
open Ch27ReparametrizeHeight
variable {X E V W P N : Type*} [TopologicalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup N] [NormedSpace ℝ N]

def signedHeight (z : P × N) : ℝ := ‖z.1‖ ^ 2 - ‖z.2‖ ^ 2

/-- An explicitly given old signed model transfers through the precise
linear isometry to a chart with literally the same positive and negative
coordinate spaces. This does not assume uniqueness of inertia. -/
theorem transfer_signed_height (f : X → ℝ) (x : X) (u : E)
    (Q : V → ℝ) (B : W → ℝ) (T : V ≃ₗ[ℝ] W) (S : W ≃L[ℝ] (P × N))
    (ht : ∀ v, Q v = B (T v)) (hsign : ∀ w, B w = signedHeight (S w))
    (a : OpenPartialHomeomorph X (E × V)) (hs : x ∈ a.source)
    (ha : a x = (u,0))
    (hheight : ∀ y ∈ a.target, f (a.symm y) - f x = Q y.2) :
    ∃ b : OpenPartialHomeomorph X (E × (P × N)), b.source = a.source ∧
      x ∈ b.source ∧ (u,0) ∈ b.target ∧ b x = (u,0) ∧ b.symm (u,0) = x ∧
        (∀ y ∈ b.target, f (b.symm y) - f x = signedHeight y.2) := by
  let U := T.toContinuousLinearEquiv.trans S
  exact reparametrize_centered_height f x u Q signedHeight U
    (fun v ↦ (ht v).trans (hsign (T v))) a hs ha hheight

end CannasHarness.Smooth.Ch27SignedChartTransfer
