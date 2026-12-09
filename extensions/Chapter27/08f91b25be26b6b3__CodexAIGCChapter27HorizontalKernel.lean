import Mathlib.Analysis.Calculus.FDeriv.CompCLM

set_option autoImplicit false
open Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch27HorizontalKernel
open ContinuousLinearMap
variable {X E V : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- A local slice of actual ambient critical points maps horizontally into
the kernel of the ambient second derivative. No converse or transversality
of a preselected complement is used here. -/
theorem horizontal_image_annihilated (f : X → ℝ) (g : E × V → X) (u : E)
    (hg : DifferentiableAt ℝ g (u,0))
    (hf : DifferentiableAt ℝ (fderiv ℝ f) (g (u,0)))
    (hc : ∀ᶠ b in 𝓝 u, fderiv ℝ f (g (b,0)) = 0) (b : E) :
    fderiv ℝ (fderiv ℝ f) (g (u,0)) (fderiv ℝ g (u,0) (b,0)) = 0 := by
  let j : E →L[ℝ] E × V := inl ℝ E V
  have h₁ := hg.hasFDerivAt.comp u j.hasFDerivAt
  have h₂ := hf.hasFDerivAt.comp u h₁
  have hc' : (fun _ : E ↦ (0 : X →L[ℝ] ℝ)) =ᶠ[𝓝 u]
      ((fderiv ℝ f) ∘ (g ∘ j)) := hc.mono fun _ h ↦ h.symm
  have hh := (h₂.congr_of_eventuallyEq hc').unique
    (hasFDerivAt_const (𝕜 := ℝ) (0 : X →L[ℝ] ℝ) u)
  exact congrArg (fun A : E →L[ℝ] (X →L[ℝ] ℝ) ↦ A b) hh

end CannasHarness.Smooth.Ch27HorizontalKernel
