import CannasHarness.Chapter14ActualHolomorphicOneCoefficientCriterion
import CannasHarness.Chapter14ActualNativeHolomorphicH10Pullback

/-!
# The actual H^(1,0) cycles are exactly the genuine holomorphic coefficient fields

The type is already the original native (1,0) carrier. Vanishing of
its true outgoing bar-partial is tested in actual charts by genuine
complex differentiability of its fixed chart coefficients. No sheaf
or higher cohomology statement is needed.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1420000
noncomputable section

open Set Filter ChartedSpace Module
open scoped ContDiff Manifold TensorProduct Topology
namespace CannasHarness.Chapter14ActualComplexification

section Criterion
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ]

theorem cx_actual_native_h10_bar_chart_zero_iff_holomorphic_coeff_at
    (B : Basis κ ℂ (Cx E)) (w : cxActualNativeSmoothBidegree E M 1 0)
    (a : M) (z : E) (hz : z ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E M a (cxActualNativeDolbeaultDifferential E M 1 0 w).val z = 0 ↔
      ∀ t : Fin 1 → κ,
        DifferentiableAt ℂ (fun y => cxActualAtlasFormInChart E M a w.val y (fun i => B (t i))) z := by
  let W := cxActualAtlasFormInChart E M a w.val
  have hd : DifferentiableAt ℝ (fun y => cxActualAltCoeff B (W y)) z :=
    cx_actual_native_chart_table_differentiable E M B a w.val w.property.1 hz
  have ht : ∀ᶠ y in 𝓝 z, W y ∈ cxNativeExactGrade E (cxAtlasModelJ E) (1 : Fin 2) :=
    eventually_of_mem ((chartAt E a).open_target.mem_nhds hz)
      (fun _ hy => cx_actual_type_section_in_chart_model_grade E M (1 : Fin 2) a w hy)
  have H := cx_actual_native_typed_exterior_projected_chart E M B (1 : Fin 3) a w z hz
  change cxActualAtlasFormInChart E M a (cxActualNativeDolbeaultDifferential E M 1 0 w).val z =
    cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) (1 : Fin 3)
      (cxActualLocalSignedExterior B W z) at H
  have hneg := cx_actual_local_positive_one_bar_zero_iff_negative_slot E B W z hd ht
  have hcr := cx_actual_one_negative_deriv_slot_iff_CR E B W z hd
  dsimp only at hneg hcr
  rw [H, hneg, hcr]
  have hR (t : Fin 1 → κ) :
      DifferentiableAt ℝ (fun y => W y (fun i => B (t i))) z :=
    ((w.property.1 a (fun i => B (t i))).contDiffAt
      ((chartAt E a).open_target.mem_nhds hz)).differentiableAt (by simp)
  constructor
  · intro h t
    exact (cx_actual_native_scalar_differentiable_iff_CR (hR t)).mpr (h t)
  · intro h t
    exact (cx_actual_native_scalar_differentiable_iff_CR (hR t)).mp (h t)

theorem cx_actual_native_h10_bar_zero_iff_holomorphic_chart_coeff
    (B : Basis κ ℂ (Cx E)) (w : cxActualNativeSmoothBidegree E M 1 0) :
    cxActualNativeDolbeaultDifferential E M 1 0 w = 0 ↔
      ∀ (a : M) (t : Fin 1 → κ),
        DifferentiableOn ℂ (fun y => cxActualAtlasFormInChart E M a w.val y (fun i => B (t i)))
          (chartAt E a).target := by
  constructor
  · intro h a t z hz
    have H : cxActualAtlasFormInChart E M a (cxActualNativeDolbeaultDifferential E M 1 0 w).val z = 0 := by
      rw [h]
      change cxActualNativeChartReadLinear E M a z (0 : cxNativeAltField E M 2) = 0
      exact map_zero _
    exact DifferentiableAt.differentiableWithinAt
      ((cx_actual_native_h10_bar_chart_zero_iff_holomorphic_coeff_at E M B w a z hz).mp H t)
  · intro h
    apply Subtype.ext
    funext x
    let a := chartAt E x
    have hx : x ∈ a.source := mem_chart_source E x
    have hz : a x ∈ a.target := a.map_source hx
    have H := (cx_actual_native_h10_bar_chart_zero_iff_holomorphic_coeff_at E M B w x (a x) hz).mpr
      (fun t => (h x t (a x) hz).differentiableAt (a.open_target.mem_nhds hz))
    change cxNativeAtlasCoordinates E M x (a.symm (a x))
      ((cxActualNativeDolbeaultDifferential E M 1 0 w).val (a.symm (a x))) = 0 at H
    rw [a.left_inv hx] at H
    apply cx_actual_native_alt_chart_coordinates_injective E M 2 x x hx
    change cxNativeAtlasCoordinates E M x x ((cxActualNativeDolbeaultDifferential E M 1 0 w).val x) =
      cxAltRealPull (cxRealChartDInv E M x x).toLinearMap 0
    rw [map_zero]
    exact H

end Criterion

#print axioms cx_actual_native_h10_bar_chart_zero_iff_holomorphic_coeff_at
#print axioms cx_actual_native_h10_bar_zero_iff_holomorphic_chart_coeff

end CannasHarness.Chapter14ActualComplexification
