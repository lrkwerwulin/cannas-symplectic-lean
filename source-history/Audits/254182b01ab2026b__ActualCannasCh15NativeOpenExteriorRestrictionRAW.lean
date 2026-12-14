import CannasHarness.Chapter15ActualOpenTypedExteriorNaturality

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open ChartedSpace TopologicalSpace Module
open scoped Manifold ContDiff
open CannasHarness.Chapter14ActualComplexification

section
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]

theorem actualCannasCh15Raw_open_all_degree_complex_linear_d (U : Opens M) (k : ℕ) :
    (cxActualNativeExteriorLinear E U k).comp (cxActualNativeCoeffToOpen E M U) =
      (cxActualNativeCoeffToOpen E M U).comp (cxActualNativeExteriorLinear E M k) := by
  apply LinearMap.ext
  intro w
  exact cx_actual_native_d_to_open E M U w

theorem actualCannasCh15Raw_open_actual_form_pull_commutes_d (U : Opens M) (k : ℕ)
    (w : cxNativeCoeffSections E M ∞ k) :
    (cxActualNativeSmoothExterior E U (cxActualNativeCoeffToOpen E M U w)).val =
      cxNativeFieldPull E U E M (Subtype.val : U → M) (cxActualNativeSmoothExterior E M w).val := by
  rw [cx_actual_native_d_to_open E M U w]
  exact cx_actual_native_coeff_to_open_is_pull E M U _

theorem actualCannasCh15Raw_nested_open_both_components {U V : Opens M} (hUV : U ≤ V)
    (k : ℕ) (p : Fin (k+1)) (w : cxNativeCoeffTypeSections E V ∞ k p) (x : U) :
    (cxActualNativePartial E U (cxActualNativeTypeOpenRestrict E M p hUV w)).val x =
      (cxActualNativePartial E V w).val (Opens.inclusion hUV x) ∧
    (cxActualNativeBarPartial E U (cxActualNativeTypeOpenRestrict E M p hUV w)).val x =
      (cxActualNativeBarPartial E V w).val (Opens.inclusion hUV x) := by
  rw [cx_actual_native_partial_open_restrict E M hUV w,
    cx_actual_native_bar_partial_open_restrict E M hUV w]
  exact ⟨rfl,rfl⟩

end

#print axioms actualCannasCh15Raw_open_all_degree_complex_linear_d
#print axioms actualCannasCh15Raw_open_actual_form_pull_commutes_d
#print axioms actualCannasCh15Raw_nested_open_both_components
