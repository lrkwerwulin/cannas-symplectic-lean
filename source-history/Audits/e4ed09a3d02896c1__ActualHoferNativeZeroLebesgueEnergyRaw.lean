import CannasHarness.Chapter11HoferNativePositiveLocalEnergy

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal
open Set MeasureTheory CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy

/-- Literal source-volume integral, differentiated cutoff pullback and
both native derivatives; no imported positivity/vanishing assertion. -/
theorem actual_hofer_zero_real_product_integral_derivatives_raw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (u : ℝ×ℝ→M)
    {U : Set (ℝ×ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) ∞ u U)
    (a : ℝ×ℝ→ℝ) (φ : ℝ→ℝ) (ha : ContDiffOn ℝ ∞ a U) (hφ : ContDiff ℝ ∞ φ)
    (hCR : ∀ z∈U, CylindricalCRAt α R (J (u z)) u a z)
    (hφ0 : ∀ z∈U, 0<φ (a z)) (hφd : ∀ z∈U, 0<deriv φ (a z))
    (hJ0 : ∀ p, J p 0=0)
    (hJ : ∀ p v, Form.eval₁ α p v=0 → v≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (h0 : (∫⁻ x in U, ENNReal.ofReal
      (Form.eval₂ (Form.exteriorDerivative (fun z =>
        φ (a z) • (Form.pullback (E:=ℝ×ℝ) u α) z)) x (1,0) (0,1)) ∂volume)=0) :
    ∀ z∈U, fderiv ℝ a z=0 ∧ mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) u z=0 := by
  exact actual_hofer_zero_cutoff_integral_all_derivatives α hα R hR J u hU hu a φ ha hφ
    hCR hφ0 hφd hJ0 hJ h0

#print axioms actual_hofer_zero_real_product_integral_derivatives_raw
