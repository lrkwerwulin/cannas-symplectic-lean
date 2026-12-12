import CannasHarness.Chapter11HoferNativeCutoffEnergy

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy

/-- Audit with the actual form, original tangent derivative inputs, and
literal standard orientation. No energy-density or positivity oracle. -/
theorem actual_hofer_open_domain_positive_cutoff_energy_raw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (hα : α.IsSmooth)
    (R : SmoothVectorField E M) (hR : IsReebVectorField α R)
    (u : ℝ×ℝ → M) (a : ℝ×ℝ → ℝ) (φ : ℝ→ℝ) (J : E→E)
    {U : Set (ℝ×ℝ)} (hU : IsOpen U)
    (hu : ContMDiffOn 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) ∞ u U) (z : ℝ×ℝ) (hz : z∈U)
    (ha : DifferentiableAt ℝ a z) (hφ : DifferentiableAt ℝ φ (a z))
    (hs : fderiv ℝ a z (1,0) = Form.eval₁ α (u z)
      (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) u z (0,1)))
    (ht : fderiv ℝ a z (0,1) = -Form.eval₁ α (u z)
      (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) u z (1,0)))
    (hξ : reebProjection α R (u z) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) u z (0,1)) =
      J (reebProjection α R (u z) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) u z (1,0))))
    (hφ0 : 0≤φ (a z)) (hφd : 0≤deriv φ (a z))
    (hJ : ∀ v : E, Form.eval₁ α (u z) v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) (u z) v (J v)) :
    0≤Form.eval₂ (Form.exteriorDerivative (fun x =>
      φ (a x) • (Form.pullback (E:=ℝ×ℝ) u α) x)) z (1,0) (0,1) := by
  exact actual_hofer_density_nonnegative α hα R hR J u hU hu a φ z hz ha hφ
    ⟨hs,ht,hξ⟩ hφ0 hφd hJ

#print axioms actual_hofer_open_domain_positive_cutoff_energy_raw
