import CannasHarness.HW23ActualRadialDefining

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000
noncomputable section
open Set ChartedSpace
open scoped Manifold ContDiff
open CannasHarness.Smooth.HW23ActualRadialDefining
open CannasHarness.Smooth.HW23ActualUniformRadialJet

theorem audit_nativeSquaredDistanceDefining_differential
    {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    (p : M) (e : E ≃ₗᵢ[ℝ] ℂ) (r t : ℝ) (hr : 0 < r)
    (ht : extChartAt 𝓘(ℝ,E) p p + r • e.symm (Complex.exp (Complex.I * (t : ℂ))) ∈
      (extChartAt 𝓘(ℝ,E) p).target) :
    let c := extChartAt 𝓘(ℝ,E) p
    let y := c p + r • e.symm (Complex.exp (Complex.I * (t : ℂ)))
    let q := c.symm y
    let φ := fun q' : M => dist (c q') (c p) ^ 2 - r ^ 2
    let v :=
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) c.symm y)
        (e.symm (Complex.exp (Complex.I * (t : ℂ))))
    φ q = 0 ∧
    (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) φ q) v = 2*r ∧
    (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) φ q) ≠ 0 := by
  have h := nativeRadialDefining_regular_circle p e r t hr ht
  have hφ : nativeRadialDefining p e r = (fun q' : M =>
      dist (extChartAt 𝓘(ℝ,E) p q') (extChartAt 𝓘(ℝ,E) p p) ^ 2 - r ^ 2) := by
    funext q'
    exact chartRadialDefining_eq p e r (extChartAt 𝓘(ℝ,E) p q')
  rw [hφ] at h
  exact h

#print axioms audit_nativeSquaredDistanceDefining_differential
