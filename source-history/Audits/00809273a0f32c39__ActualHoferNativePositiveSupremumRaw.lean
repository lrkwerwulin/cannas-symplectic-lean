import CannasHarness.Chapter11HoferNativeSupremumEnergy

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal
open Set MeasureTheory CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy

/-- Audit literal positivity of the supremum of actual cutoff
differentials integrated with real product Lebesgue volume. -/
theorem actual_hofer_positive_literal_cutoff_supremum_raw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (u : ℝ×ℝ→M)
    {U : Set (ℝ×ℝ)} (hU : IsOpen U) (hconn : IsPreconnected U)
    (hu : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) ∞ u U)
    (a : ℝ×ℝ→ℝ) (ha : ContDiffOn ℝ ∞ a U)
    (hCR : ∀ z∈U, CylindricalCRAt α R (J (u z)) u a z)
    (hJ0 : ∀ p, J p 0=0)
    (hJ : ∀ p v, Form.eval₁ α p v=0 → v≠0 →
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hNC : ∃ x∈U,∃ y∈U, (a x,u x)≠(a y,u y)) :
    0 < ⨆ c : AdmissibleHoferCutoff, ∫⁻ x in U, ENNReal.ofReal
      (Form.eval₂ (Form.exteriorDerivative (fun z =>
        c.toFun (a z) • (Form.pullback (E:=ℝ×ℝ) u α) z)) x (1,0) (0,1)) ∂volume := by
  exact actual_hofer_supremum_positive_of_nonconstant α hα R hR J u hU hconn hu a ha
    hCR hJ0 hJ hNC

#print axioms actual_hofer_positive_literal_cutoff_supremum_raw
