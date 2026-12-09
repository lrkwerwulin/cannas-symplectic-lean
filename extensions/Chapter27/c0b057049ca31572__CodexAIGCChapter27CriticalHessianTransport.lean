import Mathlib.Analysis.Calculus.FDeriv.CompCLM

set_option autoImplicit false
open Filter
open scoped Topology
namespace CannasHarness.Smooth.Ch27CriticalHessianTransport
open ContinuousLinearMap

variable {X Y Z : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The full second derivative at a critical point transports by both copies
of the first derivative of the coordinate change: the second derivative of
the coordinate change contributes zero, because the outer derivative is zero. -/
theorem fderiv_fderiv_comp_apply_of_critical
    (f : Y → Z) (g : X → Y) (p : X)
    (hg : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ g x)
    (hf : ∀ᶠ x in 𝓝 p, DifferentiableAt ℝ f (g x))
    (hg₂ : DifferentiableAt ℝ (fderiv ℝ g) p)
    (hf₂ : DifferentiableAt ℝ (fderiv ℝ f) (g p))
    (hcrit : fderiv ℝ f (g p) = 0) (v w : X) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) p v w =
      fderiv ℝ (fderiv ℝ f) (g p) (fderiv ℝ g p v) (fderiv ℝ g p w) := by
  have hh := (hf₂.hasFDerivAt.comp p
    ((Filter.Eventually.self_of_nhds hg).hasFDerivAt)).clm_comp hg₂.hasFDerivAt
  have heq : fderiv ℝ (f ∘ g) =ᶠ[𝓝 p]
      (fun x ↦ (fderiv ℝ f (g x)).comp (fderiv ℝ g x)) := by
    exact (hf.and hg).mono fun x hx ↦ fderiv_comp x hx.1 hx.2
  rw [(hh.congr_of_eventuallyEq heq).fderiv]
  simp [hcrit]

end CannasHarness.Smooth.Ch27CriticalHessianTransport
