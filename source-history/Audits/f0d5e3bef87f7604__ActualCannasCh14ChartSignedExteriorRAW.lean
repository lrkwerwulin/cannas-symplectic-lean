import CannasHarness.Chapter14ActualChartCoefficientExterior

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1130000

open Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace ActualCannasCh14ChartSignedExteriorRAW
open CannasHarness.Chapter14ActualComplexification

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] {k : ℕ}

theorem original_fderiv_of_true_chart_table_is_an_actual_alternating_table
    (B : Basis κ ℂ (ℂ ⊗[ℝ] E)) (a : M) (w : cxNativeAltField E M k)
    (hw : cxNativeAtlasCoeffRegular E M ∞ w) (x : E) (hx : x ∈ (chartAt E a).target) (u : E) :
    let D := fderiv ℝ (fun y => cxActualAltCoeff B (cxActualAtlasFormInChart E M a w y)) x u
    cxActualAltCoeff B (cxActualAltDecode B D) = D :=
  cx_actual_native_chart_table_derivative_valid E M B a w hw hx u

theorem original_true_chart_derivative_is_linear_in_each_slot_and_repeated_slots_vanish
    (B : Basis κ ℂ (ℂ ⊗[ℝ] E)) (a : M) (w : cxNativeAltField E M k)
    (x : E) (z : ℂ ⊗[ℝ] E) (u : Fin k → ℂ ⊗[ℝ] E) {i j : Fin k}
    (h : u i = u j) (hne : i ≠ j) :
    let D : (ℂ ⊗[ℝ] E) →ₗ[ℂ] (ℂ ⊗[ℝ] E) [⋀^Fin k]→ₗ[ℂ] ℂ :=
      cxActualComplexAltSlotD B (cxActualAtlasFormInChart E M a w) x
    D z u = 0 :=
  cx_actual_complex_alt_slot_D_repeated_zero B (cxActualAtlasFormInChart E M a w) x z u h hne

theorem original_signed_true_chart_formula_on_actual_tangent_lifts
    (B : Basis κ ℂ (ℂ ⊗[ℝ] E)) (a : M) (w : cxNativeAltField E M k)
    (hw : cxNativeAtlasCoeffRegular E M ∞ w) (x : E) (hx : x ∈ (chartAt E a).target)
    (v : Fin (k+1) → E) :
    cxActualChartSignedExterior E M B a w x (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) =
      ∑ i : Fin (k+1), (-1 : ℂ)^i.val *
        fderiv ℝ (fun y => cxActualAtlasFormInChart E M a w y
          (fun j => (1 : ℂ) ⊗ₜ[ℝ] v (i.succAbove j))) x (v i) :=
  cx_actual_chart_signed_exterior_real_lift_formula E M B a w hw hx v

theorem original_fixed_actual_chart_two_finite_bases_have_same_signed_exterior
    (B : Basis κ ℂ (ℂ ⊗[ℝ] E)) (C : Basis κ' ℂ (ℂ ⊗[ℝ] E))
    (a : M) (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    (x : E) (hx : x ∈ (chartAt E a).target) :
    cxActualChartSignedExterior E M B a w x = cxActualChartSignedExterior E M C a w x :=
  cx_actual_chart_signed_exterior_basis_independent E M B C a w hw hx

#print axioms original_fderiv_of_true_chart_table_is_an_actual_alternating_table
#print axioms original_true_chart_derivative_is_linear_in_each_slot_and_repeated_slots_vanish
#print axioms original_signed_true_chart_formula_on_actual_tangent_lifts
#print axioms original_fixed_actual_chart_two_finite_bases_have_same_signed_exterior

end ActualCannasCh14ChartSignedExteriorRAW
