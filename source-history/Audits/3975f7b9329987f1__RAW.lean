import CannasHarness.HW23ActualSurfacePrimitiveTangent

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set ChartedSpace IsManifold
open scoped Manifold ContDiff

namespace CannasHarness.Audit.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.HW23ActualSurfacePrimitiveTangent
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local notation "C" => AddCircle (2 * Real.pi)
local instance : ChartedSpace ℝ C := actualAddCircleChartedSpace _ Real.two_pi_pos

theorem actual_surface_tangent_signed_unit_weight_RAW
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [AddAction C M] (p : M)
    (hA : ContMDiff (𝓘(ℝ,ℝ).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun gq : C × M => gq.1 +ᵥ gq.2))
    (hp : ∀ g : C, g +ᵥ p = p) (e : E ≃ₗᵢ[ℝ] ℂ)
    (hFinite : ({q : M | ∀ g : C, g +ᵥ q = q} : Set M).Finite)
    (hFree : ∀ q : M, (¬ ∀ g : C, g +ᵥ q = q) → ∀ g : C, g +ᵥ q = q → g = 0)
    (hN : ∀ (g : C) (v : E),
      ‖(show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : M => g +ᵥ q) p) v‖ = ‖v‖) :
    ∃ n : ℤ, (n = 1 ∨ n = -1) ∧ ∀ (t : ℝ) (v : E),
      e ((show E →L[ℝ] E from
        mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : M => (t : C) +ᵥ q) p) v) =
          Complex.exp ((n : ℂ) * Complex.I * (t : ℂ)) * e v := by
  obtain ⟨n,hn,hFormula,_⟩ := actualSurface_orientedTangent_primitiveWeight p hA hp e hFinite hFree hN
  exact ⟨n,hn,hFormula⟩

#print axioms actual_surface_tangent_signed_unit_weight_RAW
end CannasHarness.Audit.HW23ActualSurfacePrimitiveTangent
