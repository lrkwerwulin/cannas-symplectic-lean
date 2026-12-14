import CannasHarness.HW23ActualUniformRadialJet

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Audit.HW23ActualUniformRadialJet
open CannasHarness.Smooth.HW23ActualUniformRadialJet
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local notation "C" => AddCircle (2 * Real.pi)
local instance : ChartedSpace ℝ C := actualAddCircleChartedSpace _ Real.two_pi_pos

theorem actual_radian_chart_small_circle_uniform_RAW
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction C M] (p : M) (e : E ≃ₗᵢ[ℝ] ℂ)
    (hA : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun gq : C × M => gq.1 +ᵥ gq.2))
    (hp : ∀ g : C, g +ᵥ p = p)
    (hFinite : ({q : M | ∀ g : C, g +ᵥ q = q} : Set M).Finite)
    (hFree : ∀ q : M, (¬ ∀ g : C, g +ᵥ q = q) → ∀ g : C, g +ᵥ q = q → g = 0)
    (hN : ∀ (g : C) (v : E),
      ‖(show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : M => g +ᵥ q) p) v‖ = ‖v‖) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧
      ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ r : ℝ, 0 < r → r < δ → ∀ t : ℝ,
        let c := extChartAt 𝓘(ℝ,E) p
        let u := Complex.exp (Complex.I * (t : ℂ))
        let y := c p + r • e.symm u
        y ∈ c.target ∧
        ‖e (r⁻¹ • deriv (fun s : ℝ => c ((s : C) +ᵥ c.symm y)) 0) -
          (n : ℂ) * Complex.I * u‖ < ε :=
  actualOriginalUniformSmallCircleGenerator p e hA hp hFinite hFree hN

#print axioms actual_radian_chart_small_circle_uniform_RAW
end CannasHarness.Audit.HW23ActualUniformRadialJet
