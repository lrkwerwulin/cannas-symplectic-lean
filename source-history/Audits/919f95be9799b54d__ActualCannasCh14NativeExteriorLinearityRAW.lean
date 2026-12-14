import CannasHarness.Chapter14ActualNativeTypedExteriorLinear

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1090000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold TensorProduct
namespace ActualCannasCh14NativeExteriorLinearityRAW
open CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ] {k : ℕ}

theorem actual_complex_linearity_of_same_smooth_output (c : ℂ)
    (w z : cxNativeCoeffSections E M ∞ k) :
    cxActualNativeExteriorLinear E M k (c • w + z) =
       c • cxActualNativeSmoothExterior E M w + cxActualNativeSmoothExterior E M z := by
  simpa only [cx_actual_native_exterior_linear_apply] using
    (show cxActualNativeExteriorLinear E M k (c • w + z) =
      c • cxActualNativeExteriorLinear E M k w + cxActualNativeExteriorLinear E M k z by
        rw [map_add, map_smul])

theorem actual_native_linear_and_same_signed_chart (B : Basis κ ℂ (Cx E)) (a : M)
    (c : ℂ) (w z : cxNativeCoeffSections E M ∞ k) (y : E)
    (hy : y ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E M a (cxActualNativeExteriorLinear E M k (c • w + z)).val y =
      c • cxActualChartSignedExterior E M B a w.val y + cxActualChartSignedExterior E M B a z.val y := by
  apply (cx_actual_smooth_exterior_true_chart E M B a (c • w + z) y hy).trans
  rw [cx_actual_chart_signed_exterior_add E M B a (c • w) z hy,
    cx_actual_chart_signed_exterior_complex_smul E M B a c w hy]

theorem actual_two_bidegree_linear_carriers (p : Fin (k+1)) (c : ℂ)
    (w z : cxNativeCoeffTypeSections E M ∞ k p) :
    cxActualNativePartialLinear E M p (c • w + z) =
        c • cxActualNativePartial E M w + cxActualNativePartial E M z ∧
      cxActualNativeBarPartialLinear E M p (c • w + z) =
        c • cxActualNativeBarPartial E M w + cxActualNativeBarPartial E M z :=
  ⟨cx_actual_native_partial_complex_affine E M p c w z,
    cx_actual_native_bar_partial_complex_affine E M p c w z⟩

theorem actual_native_bundled_sum (p : Fin (k+1))
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    (cxActualNativeExteriorLinear E M k (cxActualNativeTypeInclusionLinear E M p w)).val =
      (cxActualNativeBarPartialLinear E M p w).val + (cxActualNativePartialLinear E M p w).val :=
  cx_actual_native_typed_exterior_is_sum E M w

end

#print axioms actual_complex_linearity_of_same_smooth_output
#print axioms actual_native_linear_and_same_signed_chart
#print axioms actual_two_bidegree_linear_carriers
#print axioms actual_native_bundled_sum

end ActualCannasCh14NativeExteriorLinearityRAW
