import CannasHarness.Chapter16ActualNativeHolomorphicTypedExteriorNaturality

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

theorem actualCannasCh16Raw_high_degree_native_exterior_pullback_linear (r : ℕ)
    (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) :
    (cxActualNativeExteriorLinear E M (r+3)).comp (cxActualNativePullbackSmooth E M F N g hg) =
      (cxActualNativePullbackSmooth E M F N g hg).comp (cxActualNativeExteriorLinear F N (r+3)) :=
  cx_actual_native_d_finite_holomorphic_pullback_linear E M F N g hg

theorem actualCannasCh16Raw_exact_native_both_typed_pullbacks_agree (r : ℕ)
    (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g) (p : Fin (r+4))
    (w : cxNativeCoeffTypeSections F N ∞ (r+3) p) (x : M) :
    (cxActualNativePartial E M (cxActualNativePullbackSmoothType E M F N g hg p w)).val x =
        cxNativeFieldPull E M F N g (cxActualNativePartial F N w).val x ∧
    (cxActualNativeBarPartial E M (cxActualNativePullbackSmoothType E M F N g hg p w)).val x =
        cxNativeFieldPull E M F N g (cxActualNativeBarPartial F N w).val x := by
  rw [cx_actual_native_partial_finite_holomorphic_pullback E M F N g hg p w,
    cx_actual_native_bar_partial_finite_holomorphic_pullback E M F N g hg p w]
  exact ⟨rfl,rfl⟩

end

#print axioms actualCannasCh16Raw_high_degree_native_exterior_pullback_linear
#print axioms actualCannasCh16Raw_exact_native_both_typed_pullbacks_agree
