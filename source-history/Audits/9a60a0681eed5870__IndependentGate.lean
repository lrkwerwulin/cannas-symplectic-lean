import CannasHarness.Chapter30ActualCircleCurvatureHorizontal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 17000000
noncomputable section
open Set Function Topology Manifold
open scoped ContDiff Manifold
namespace CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw

variable {G F Z : Type*} [Group G] [TopologicalSpace G] [ChartedSpace ℝ G]
  [LieGroup 𝓘(ℝ,ℝ) ∞ G]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace Z] [ChartedSpace F Z] [IsManifold 𝓘(ℝ,F) ∞ Z]
local notation "IF" => 𝓘(ℝ,F)

/-- Native actual dα, not a horizontal-projected curvature
definition: the original invariant normalized one-form alone
suffices to kill the original circle generator in both slots. -/
theorem raw_original_circle_connection_exterior_curvature_horizontal
    (φ : SmoothAction ℝ G F Z) (α : Form F Z 1) (hα : α.IsSmooth)
    (hNorm : ∀ z : Z, Form.eval₁ α z (φ.fundamental (1:ℝ) z)=1)
    (hInv : ∀ g z (v : F), Form.eval₁ α (φ.action g z)
      ((show F→L[ℝ] F from mfderiv IF IF (φ.action g) z) v)=Form.eval₁ α z v)
    (z : Z) (X : ℝ) (v : F) :
    Form.eval₂ (Form.exteriorDerivative α) z (φ.fundamental X z) v=0 ∧
      Form.eval₂ (Form.exteriorDerivative α) z v (φ.fundamental X z)=0 := by
  have h := actual_circle_curvature_annihilates_fundamental φ α hα hNorm hInv z X v
  let Ω : F [⋀^Fin 2]→L[ℝ] ℝ := Form.exteriorDerivative α z
  let J : F := φ.fundamental X z
  have h1 : nativePairContraction Ω J v=0 := (nativePairContraction_eval Ω J v).trans h
  refine ⟨h,?_⟩
  change Ω ![v,J]=0
  rw [← nativePairContraction_eval Ω,nativePairContraction_swap Ω v J,h1,neg_zero]

#print axioms raw_original_circle_connection_exterior_curvature_horizontal
end CannasHarness.Smooth.Ch30ActualCircleCoupling.Raw
