import CannasHarness.Chapter14ActualComplexAtlasProjection

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000

open Set ChartedSpace
open scoped ContDiff Manifold TensorProduct
namespace ActualCannasCh14ComplexAtlasProjectionRAW
open CannasHarness.Chapter14ActualComplexification

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "IR" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℂ,E)

theorem original_underlying_real_manifold_from_the_same_genuine_complex_atlas
    (n : ℕ∞ω) [IsManifold IC n M] : IsManifold IR n M :=
  cx_same_complex_atlas_real E M n

variable [IsManifold 𝓘(ℂ,E) 1 M]

theorem original_actual_extended_chart_forward_inverse_from_only_complex_atlas
    (a x : M) (h : x ∈ (chartAt E a).source) :
    let D : TangentSpace IR x →L[ℝ] E := mfderiv IR IR (extChartAt IR a) x
    let DI : E →L[ℝ] TangentSpace IR x :=
      mfderivWithin IR IR (extChartAt IR a).symm (Set.range IR) (extChartAt IR a x)
    D.comp DI = ContinuousLinearMap.id ℝ E ∧
      DI.comp D = ContinuousLinearMap.id ℝ (TangentSpace IR x) :=
  ⟨cx_real_chart_deriv_right E M a x h, cx_real_chart_deriv_left E M a x h⟩

theorem original_real_derivative_is_restriction_of_actual_complex_overlap_derivative
    (a b x : M) (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) :
    let f : E → E := ((chartAt E a).symm.trans (chartAt E b) : OpenPartialHomeomorph E E)
    let y := chartAt E a x
    fderiv ℝ f y = (fderiv ℂ f y).restrictScalars ℝ :=
  (cx_actual_overlap_differentiable E M ha hb).fderiv_restrictScalars ℝ

theorem original_literal_native_tangent_J_is_independent_of_chart_anchor
    (a b x : M) (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source)
    (v : TangentSpace IR x) :
    mfderivWithin IR IR (extChartAt IR a).symm (Set.range IR) (extChartAt IR a x)
        (Complex.I • (show E from mfderiv IR IR (extChartAt IR a) x v)) =
      mfderivWithin IR IR (extChartAt IR b).symm (Set.range IR) (extChartAt IR b x)
        (Complex.I • (show E from mfderiv IR IR (extChartAt IR b) x v)) :=
  (cx_complex_chart_inverse_induces_same_native_J E M a x ha v).symm.trans
    (cx_complex_chart_inverse_induces_same_native_J E M b x hb v)

variable [FiniteDimensional ℝ E]

theorem original_AQ_projection_of_same_form_agrees_via_the_actual_overlap
    {k : ℕ} (p : Fin (k+1)) (a b x : M)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source)
    (w : (ℂ ⊗[ℝ] TangentSpace IR x) [⋀^Fin k]→ₗ[ℂ] ℂ)
    (v : Fin k → ℂ ⊗[ℝ] E) :
    let A := mfderivWithin IR IR (extChartAt IR a).symm (Set.range IR) (extChartAt IR a x)
    let B := mfderivWithin IR IR (extChartAt IR b).symm (Set.range IR) (extChartAt IR b x)
    let ua := w.compLinearMap (A.toLinearMap.baseChange ℂ)
    let ub := w.compLinearMap (B.toLinearMap.baseChange ℂ)
    let L := fderiv ℝ
      (((chartAt E a).symm.trans (chartAt E b) : OpenPartialHomeomorph E E) : E → E) (chartAt E a x)
    let P := cxNativeGradeDecomposition E (cxAtlasModelJ E) k (cx_atlas_model_J_square E)
    (P ua p).val v = (P ub p).val (fun i => L.toLinearMap.baseChange ℂ (v i)) :=
  DFunLike.congr_fun (cx_atlas_projection_of_same_native_form_coherent E M p a b x ha hb w) v

#print axioms original_underlying_real_manifold_from_the_same_genuine_complex_atlas
#print axioms original_actual_extended_chart_forward_inverse_from_only_complex_atlas
#print axioms original_real_derivative_is_restriction_of_actual_complex_overlap_derivative
#print axioms original_literal_native_tangent_J_is_independent_of_chart_anchor
#print axioms original_AQ_projection_of_same_form_agrees_via_the_actual_overlap

end ActualCannasCh14ComplexAtlasProjectionRAW
