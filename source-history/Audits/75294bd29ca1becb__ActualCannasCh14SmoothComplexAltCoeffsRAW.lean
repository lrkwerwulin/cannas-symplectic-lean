import CannasHarness.Chapter14ActualComplexAtlasSmoothTypeSplit

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1150000

open Module ChartedSpace
open scoped Manifold ContDiff TensorProduct BigOperators DirectSum
namespace ActualCannasCh14SmoothComplexAltCoeffsRAW
open CannasHarness.Chapter14ActualComplexification

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {κ : Type*} [Fintype κ]
    {k : ℕ}

theorem original_literal_basis_word_coefficients_reconstruct_actual_alternating_form
    (b : Basis κ ℂ V) (w : V [⋀^Fin k]→ₗ[ℂ] ℂ) :
    ((Nat.factorial (Fintype.card (Fin k)) : ℂ)⁻¹) •
      (∑ u : Fin k → κ, w (fun i => b (u i)) • cxDetWedge (fun i => b.coord (u i))) = w :=
  (cx_alt_all_basis_det_expansion b w).symm

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [FiniteDimensional ℝ E] [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "IR" => 𝓘(ℝ,E)

theorem original_projection_in_true_chart_is_the_constant_model_operator
    (p : Fin (k+1)) (a : M) (y : E) (hy : y ∈ (chartAt E a).target)
    (w : cxNativeAltField E M k) (v : Fin k → ℂ ⊗[ℝ] E) :
    let x := (chartAt E a).symm y
    let D : E →L[ℝ] TangentSpace IR x :=
      mfderivWithin IR IR (extChartAt IR a).symm (Set.range IR) (extChartAt IR a x)
    let P := cxNativeGradeDecomposition E (cxAtlasModelJ E) k (cx_atlas_model_J_square E)
    (cxActualAtlasFieldProjection E M p w x).compLinearMap (D.toLinearMap.baseChange ℂ) v =
      (P ((w x).compLinearMap (D.toLinearMap.baseChange ℂ)) p).val v :=
  DFunLike.congr_fun (cx_intrinsic_projected_coeff_on_real_chart_target E M p a w y hy) v

theorem original_smooth_finite_chart_tables_remain_smooth_under_native_projection
    (p : Fin (k+1)) (b : Basis κ ℂ (ℂ ⊗[ℝ] E)) (w : cxNativeAltField E M k)
    (hw : ∀ a : M, ContDiffOn ℝ ∞
      (fun y (u : Fin k → κ) => cxActualAtlasFormInChart E M a w y (fun i => b (u i)))
      (chartAt E a).target) :
    ∀ a : M, ContDiffOn ℝ ∞
      (fun y (u : Fin k → κ) => cxActualAtlasFormInChart E M a
        (cxActualAtlasFieldProjection E M p w) y (fun i => b (u i))) (chartAt E a).target :=
  (cx_native_atlas_coeff_regular_iff E M ∞ b _).mp
    (cx_native_atlas_true_projection_coefficient_regular E M ∞ p w
      ((cx_native_atlas_coeff_regular_iff E M ∞ b w).mpr hw))

theorem original_smooth_native_typed_field_split_unique
    (w : cxNativeCoeffSections E M ∞ k) :
    ∃! a : cxNativeCoeffTypeFamily E M ∞ k, (∑ p, (a p).val) = w.val := by
  let B := fun p => cxNativeCoeffTypeProjection E M p w
  refine ⟨B, ?_, fun a h => cx_native_coeff_type_unique E M w a h⟩
  exact congrArg Subtype.val (cx_native_coeff_type_sum_projected E M w)

theorem original_actual_smooth_field_linear_equiv_literal_direct_sum :
    Nonempty (cxNativeCoeffSections E M ∞ k ≃ₗ[ℂ]
      (⨁ p : Fin (k+1), cxNativeCoeffTypeSections E M ∞ k p)) :=
  ⟨cxNativeCoeffTypeDirectSum E M ∞ k⟩

#print axioms original_literal_basis_word_coefficients_reconstruct_actual_alternating_form
#print axioms original_projection_in_true_chart_is_the_constant_model_operator
#print axioms original_smooth_finite_chart_tables_remain_smooth_under_native_projection
#print axioms original_smooth_native_typed_field_split_unique
#print axioms original_actual_smooth_field_linear_equiv_literal_direct_sum

end ActualCannasCh14SmoothComplexAltCoeffsRAW
