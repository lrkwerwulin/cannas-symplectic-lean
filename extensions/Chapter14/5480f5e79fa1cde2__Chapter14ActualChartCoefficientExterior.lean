import CannasHarness.Chapter14ActualComplexAltSignedExterior
import CannasHarness.Chapter14ActualComplexAtlasSmoothCoefficients

/-!
# Actual chart derivative and signed coordinate derivative

Apply the real derivative of the actual chart coefficient function on its
true open chart target, then the literal signed exterior construction.
The result is independent of the finite coefficient basis in a fixed
chart. Compatibility between different charts is not proved.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 980000
noncomputable section

open Set ChartedSpace Module
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
variable {κ : Type*} [Fintype κ] {k : ℕ}

theorem cx_actual_native_chart_table_differentiable (b : Basis κ ℂ (Cx E))
    (a : M) (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    {x : E} (hx : x ∈ (chartAt E a).target) :
    DifferentiableAt ℝ (fun y => cxActualAltCoeff b (cxActualAtlasFormInChart E M a w y)) x :=
  ((((cx_native_atlas_coeff_regular_iff E M ∞ b w).mp hw a).contDiffAt
    ((chartAt E a).open_target.mem_nhds hx)).differentiableAt (by simp))

theorem cx_actual_native_chart_table_derivative_valid (b : Basis κ ℂ (Cx E))
    (a : M) (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    {x : E} (hx : x ∈ (chartAt E a).target) (u : E) :
    let D := cxActualAltTableDerivative b (cxActualAtlasFormInChart E M a w) x u
    cxActualAltCoeff b (cxActualAltDecode b D) = D :=
  cx_actual_alt_derivative_table_valid b (cxActualAtlasFormInChart E M a w) x
    (cx_actual_native_chart_table_differentiable E M b a w hw hx) u

def cxActualChartSignedExterior (b : Basis κ ℂ (Cx E))
    (a : M) (w : cxNativeAltField E M k) (x : E) : ActualAlt (Fin (k+1)) (Cx E) :=
  cxActualLocalSignedExterior b (cxActualAtlasFormInChart E M a w) x

theorem cx_actual_chart_signed_exterior_real_lift_formula (b : Basis κ ℂ (Cx E))
    (a : M) (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    {x : E} (hx : x ∈ (chartAt E a).target) (v : Fin (k+1) → E) :
    cxActualChartSignedExterior E M b a w x (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) =
      ∑ i : Fin (k+1), (-1 : ℂ)^i.val *
        fderiv ℝ (fun y => cxActualAtlasFormInChart E M a w y
          (fun j => (1 : ℂ) ⊗ₜ[ℝ] v (i.succAbove j))) x (v i) :=
  cx_actual_local_signed_exterior_on_real_lifts b (cxActualAtlasFormInChart E M a w) x
    (cx_actual_native_chart_table_differentiable E M b a w hw hx) v

theorem cx_actual_chart_signed_exterior_basis_independent {κ' : Type*} [Fintype κ']
    (b : Basis κ ℂ (Cx E)) (c : Basis κ' ℂ (Cx E))
    (a : M) (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    {x : E} (hx : x ∈ (chartAt E a).target) :
    cxActualChartSignedExterior E M b a w x = cxActualChartSignedExterior E M c a w x :=
  cx_actual_local_signed_exterior_basis_independent b c (cxActualAtlasFormInChart E M a w) x
    (cx_actual_native_chart_table_differentiable E M b a w hw hx)
    (cx_actual_native_chart_table_differentiable E M c a w hw hx)

end

#print axioms cx_actual_native_chart_table_differentiable
#print axioms cx_actual_native_chart_table_derivative_valid
#print axioms cxActualChartSignedExterior
#print axioms cx_actual_chart_signed_exterior_real_lift_formula
#print axioms cx_actual_chart_signed_exterior_basis_independent

end CannasHarness.Chapter14ActualComplexification
