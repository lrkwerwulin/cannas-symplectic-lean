import CannasHarness.Chapter11HoferNativePeriodicStripFlux

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open Set MeasureTheory CannasHarness.Smooth CannasHarness.Smooth.Ch11HoferEnergy

/-- No seam derivative, positive density, Fubini, or Stokes assertion
is given: the stated data determine the true cutoff strip boundary. -/
theorem actual_hofer_cutoff_strip_literal_flux_raw
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (α : Form E M 1) (hα : α.IsSmooth) (u : ℝ×ℝ→M)
    (hu : ContMDiff 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) ∞ u)
    (a : ℝ×ℝ→ℝ) (ha : ContDiff ℝ ∞ a) (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ)
    (huSeam : ∀ s : ℝ,u (s,1)=u (s,0)) (haSeam : ∀ s : ℝ,a (s,1)=a (s,0))
    (s₀ s₁ : ℝ) (hs : s₀≤s₁) :
    (∫ z in (Ioc s₀ s₁ ×ˢ Ioc (0:ℝ) 1), Form.eval₂
      (Form.exteriorDerivative (fun x=>φ (a x) • (Form.pullback (E:=ℝ×ℝ) u α) x))
      z (1,0) (0,1) ∂(volume.prod volume)) =
      (∫ t in (0:ℝ)..1, φ (a (s₁,t)) *
        Form.eval₁ α (u (s₁,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) u (s₁,t) (0,1))) -
      (∫ t in (0:ℝ)..1, φ (a (s₀,t)) *
        Form.eval₁ α (u (s₀,t)) (mfderiv 𝓘(ℝ,ℝ×ℝ) 𝓘(ℝ,E) u (s₀,t) (0,1))) := by
  have h := actual_hofer_cutoff_strip_boundary_flux α hα u hu a ha φ hφ huSeam haSeam s₀ s₁ hs
  simp only [nativeCutoffEndFlux,actual_cutoff_plane_coefficient_eval,
    actualHoferDensity,domainS,domainT] at h
  unfold actualCutoffPullback at h
  exact h

#print axioms actual_hofer_cutoff_strip_literal_flux_raw
