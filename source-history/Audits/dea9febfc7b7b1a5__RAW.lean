import CannasHarness.HW23ActualFreeOrbitHaarConnection

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace HW23Raw
open CannasHarness.HW23 CannasHarness.Smooth

theorem cannas_HW23_2c_actual_normalized_Haar_connection
    {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
    [MulAction Circle M]
    (h : ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin 1)).prod 𝓘(ℝ,E)) 𝓘(ℝ,E) ∞
      (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (hf : ∀ (g : Circle) (p : M), g • p = p → g = 1) :
    ∃ θ : ∀ p : M, TangentSpace 𝓘(ℝ,E) p →ₗ[ℝ] ℝ,
      (∀ (p : M) (v : TangentSpace 𝓘(ℝ,E) p),
        θ p v =
          ((hw23CircleHaarMetric h G).metric p).bilinear (circleOrbitField 𝓘(ℝ,E) M p) v /
          ((hw23CircleHaarMetric h G).metric p).bilinear
            (circleOrbitField 𝓘(ℝ,E) M p) (circleOrbitField 𝓘(ℝ,E) M p)) ∧
      ContMDiff (𝓘(ℝ,E).tangent) 𝓘(ℝ,ℝ) ∞
        (fun x : TangentBundle 𝓘(ℝ,E) M => θ x.proj x.2) ∧
      (∀ p : M, θ p (circleOrbitField 𝓘(ℝ,E) M p) = 1) ∧
      (∀ (g : Circle) (p : M) (v : TangentSpace 𝓘(ℝ,E) p),
        θ (g • p) (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun q : M => g • q) p v) = θ p v) := by
  refine ⟨hw23NormalizedMetricCovector (hw23CircleHaarMetric h G),?_,?_,?_,?_⟩
  · exact hw23NormalizedMetricCovector_apply _
  · exact hw23ActualFreeHaarConnection_smooth h G hf
  · exact hw23ActualFreeHaarConnection_normalized h G hf
  · exact hw23NormalizedHaarCovector_invariant h G

#print axioms cannas_HW23_2c_actual_normalized_Haar_connection
end HW23Raw
