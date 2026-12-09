import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Congr

/-! Second derivative under an actual smooth coordinate change, at a
critical point. Local hypotheses suffice; no global extension is used. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Filter
open scoped Topology

namespace CannasHarness.Smooth.Ch27CriticalHessianChain

variable {U E : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hessian_comp_at_critical
    (f : E → ℝ) (g : U → E) (x : U)
    (hNear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (g y) ∧ DifferentiableAt ℝ g y)
    (hf₂ : DifferentiableAt ℝ (fderiv ℝ f) (g x))
    (hg₂ : DifferentiableAt ℝ (fderiv ℝ g) x)
    (hCrit : fderiv ℝ f (g x) = 0)
    (u v : U) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) x u v =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x u) (fderiv ℝ g x v) := by
  have hc : fderiv ℝ (f ∘ g) =ᶠ[𝓝 x]
      fun y ↦ ((fderiv ℝ f ∘ g) y).comp (fderiv ℝ g y) :=
    hNear.mono fun y hy ↦ fderiv_comp y hy.1 hy.2
  have hg := hNear.self_of_nhds.2
  have hcg := hf₂.hasFDerivAt.comp x hg.hasFDerivAt
  rw [hc.fderiv_eq, (hcg.clm_comp hg₂.hasFDerivAt).fderiv]
  rw [show (fderiv ℝ f ∘ g) x = 0 from hCrit]
  simp [ContinuousLinearMap.compL_apply]

/-- Hessian congruence also respects the concrete locally equal function
obtained by two partial coordinate charts on a common overlap. -/
theorem hessian_of_eventuallyEq_comp_at_critical
    (F : U → ℝ) (f : E → ℝ) (g : U → E) (x : U)
    (hF : F =ᶠ[𝓝 x] f ∘ g)
    (hNear : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ f (g y) ∧ DifferentiableAt ℝ g y)
    (hf₂ : DifferentiableAt ℝ (fderiv ℝ f) (g x))
    (hg₂ : DifferentiableAt ℝ (fderiv ℝ g) x)
    (hCrit : fderiv ℝ f (g x) = 0)
    (u v : U) :
    fderiv ℝ (fderiv ℝ F) x u v =
      fderiv ℝ (fderiv ℝ f) (g x) (fderiv ℝ g x u) (fderiv ℝ g x v) := by
  rw [(hF.fderiv (𝕜 := ℝ)).fderiv_eq]
  exact hessian_comp_at_critical f g x hNear hf₂ hg₂ hCrit u v

end CannasHarness.Smooth.Ch27CriticalHessianChain
