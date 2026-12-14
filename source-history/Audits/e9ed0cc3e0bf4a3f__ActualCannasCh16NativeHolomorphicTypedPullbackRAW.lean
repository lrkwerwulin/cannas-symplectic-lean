import CannasHarness.Chapter16ActualNativeHolomorphicTypedPullback

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open ChartedSpace
open scoped Manifold ContDiff TensorProduct
open CannasHarness.Chapter14ActualComplexification

section
variable {E M F N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

theorem actualCannasCh16Raw_holomorphic_pullback_high_types (r : ℕ) (g : M → N)
    (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (p : Fin (r+4))
    (w : cxNativeCoeffSections F N ∞ (r+3)) :
    cxNativeCoeffTypeProjection E M p (cxActualNativePullbackSmooth E M F N g hg w) =
      cxActualNativePullbackSmoothType E M F N g hg p (cxNativeCoeffTypeProjection F N p w) :=
  cx_actual_native_finite_typed_projection_pullback E M F N g hg p w

theorem actualCannasCh16Raw_holomorphic_typed_pullback_literal_mfderiv (k : ℕ)
    (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (p : Fin (k+1))
    (w : cxNativeCoeffTypeSections F N ∞ k p) (x : M) (z : Fin k → ℂ)
    (v : Fin k → TangentSpace 𝓘(ℝ,E) x) :
    (cxActualNativePullbackSmoothType E M F N g hg p w).val x (fun i => z i ⊗ₜ[ℝ] v i) =
      w.val (g x) (fun i => z i ⊗ₜ[ℝ] mfderiv 𝓘(ℝ,E) 𝓘(ℝ,F) g x (v i)) :=
  cx_native_field_pull_on_pure_tensors E M F N g w.val x z v

end

#print axioms actualCannasCh16Raw_holomorphic_pullback_high_types
#print axioms actualCannasCh16Raw_holomorphic_typed_pullback_literal_mfderiv
