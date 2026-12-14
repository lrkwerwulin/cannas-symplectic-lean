import CannasHarness.Chapter14ActualPointwiseExteriorUniqueness

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

open Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace ActualCannasCh14NativePointwiseExteriorRAW
open CannasHarness.Chapter14ActualComplexification

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ] {k : ℕ}
local notation "IR" => 𝓘(ℝ,E)

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem original_actual_center_chart_definition_on_native_complexified_tangent
    (w : cxNativeCoeffSections E M ∞ k) (x : M) :
    let D : TangentSpace IR x →L[ℝ] E := mfderiv IR IR (extChartAt IR x) x
    let B := (Basis.ofVectorSpace ℝ E).baseChange ℂ
    cxActualNativeExteriorField E M w x =
      (cxActualChartSignedExterior E M B x w.val (chartAt E x x)).compLinearMap
        (D.toLinearMap.baseChange ℂ) :=
  cx_actual_native_exterior_at_center E M w x

theorem original_actual_inverse_chart_derivative_reads_the_same_signed_exterior
    (B : Basis κ ℂ (ℂ ⊗[ℝ] E)) (a x : M) (ha : x ∈ (chartAt E a).source)
    (w : cxNativeCoeffSections E M ∞ k) :
    let D : E →L[ℝ] TangentSpace IR x :=
      mfderivWithin IR IR (extChartAt IR a).symm (Set.range IR) (extChartAt IR a x)
    (cxActualNativeExteriorField E M w x).compLinearMap (D.toLinearMap.baseChange ℂ) =
      cxActualChartSignedExterior E M B a w.val (chartAt E a x) :=
  cx_actual_native_exterior_coordinates E M B a x ha w

theorem original_genuine_arbitrary_anchor_pullback_is_the_same_field
    (B : Basis κ ℂ (ℂ ⊗[ℝ] E)) (a x : M) (ha : x ∈ (chartAt E a).source)
    (w : cxNativeCoeffSections E M ∞ k) :
    let D : TangentSpace IR x →L[ℝ] E := mfderiv IR IR (extChartAt IR a) x
    cxActualNativeExteriorField E M w x =
      (cxActualChartSignedExterior E M B a w.val (chartAt E a x)).compLinearMap
        (D.toLinearMap.baseChange ℂ) :=
  cx_actual_native_exterior_independent_of_anchor E M B a x ha w

theorem original_unique_native_field_representing_the_signed_exterior_in_all_true_charts
    (B : Basis κ ℂ (ℂ ⊗[ℝ] E)) (w : cxNativeCoeffSections E M ∞ k) :
    ∃! η : (x : M) →
      (ℂ ⊗[ℝ] TangentSpace IR x) [⋀^Fin (k+1)]→ₗ[ℂ] ℂ,
      ∀ (a : M) (y : E), y ∈ (chartAt E a).target →
        cxActualAtlasFormInChart E M a η y = cxActualChartSignedExterior E M B a w.val y :=
  cx_actual_native_exterior_unique_chart_target E M B w

#print axioms original_actual_center_chart_definition_on_native_complexified_tangent
#print axioms original_actual_inverse_chart_derivative_reads_the_same_signed_exterior
#print axioms original_genuine_arbitrary_anchor_pullback_is_the_same_field
#print axioms original_unique_native_field_representing_the_signed_exterior_in_all_true_charts

end ActualCannasCh14NativePointwiseExteriorRAW
