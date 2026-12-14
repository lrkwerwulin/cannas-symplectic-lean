import CannasHarness.Chapter14ActualComplexAtlasProjection

/-!
# Actual alternating-coordinate equivalence at a genuine chart point

The two actual inverse real chart differentials give two inverse maps on
the literal tensor-complexified alternating fibres, not only a relation
of scalar chart evaluations.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000
noncomputable section

open Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) 1 M]
local notation "IR" => 𝓘(ℝ,E)

def cxActualNativeAltChartEquiv (k : ℕ) (a x : M) (ha : x ∈ (chartAt E a).source) :
    cxNativePointAlt E M k x ≃ₗ[ℂ] ActualAlt (Fin k) (Cx E) := by
  let A := cxRealChartDInv E M a x
  let D := cxRealChartD E M a x
  refine LinearEquiv.ofLinear (cxAltRealPull A.toLinearMap) (cxAltRealPull D.toLinearMap) ?_ ?_
  · have h : D.toLinearMap.comp A.toLinearMap = (LinearMap.id : E →ₗ[ℝ] E) :=
      congrArg (fun f : E →L[ℝ] E => f.toLinearMap) (cx_real_chart_deriv_right E M a x ha)
    rw [← cx_alt_real_pull_comp, h, cx_alt_real_pull_id]
  · have h : A.toLinearMap.comp D.toLinearMap =
        (LinearMap.id : TangentSpace IR x →ₗ[ℝ] TangentSpace IR x) :=
      congrArg (fun f : TangentSpace IR x →L[ℝ] TangentSpace IR x => f.toLinearMap)
        (cx_real_chart_deriv_left E M a x ha)
    rw [← cx_alt_real_pull_comp, h, cx_alt_real_pull_id]

theorem cx_actual_native_alt_chart_equiv_forward {k : ℕ} (a x : M)
    (ha : x ∈ (chartAt E a).source) (w : cxNativePointAlt E M k x) :
    cxActualNativeAltChartEquiv E M k a x ha w = cxNativeAtlasCoordinates E M a x w := rfl

theorem cx_actual_native_alt_chart_equiv_inverse {k : ℕ} (a x : M)
    (ha : x ∈ (chartAt E a).source) (w : ActualAlt (Fin k) (Cx E)) :
    (cxActualNativeAltChartEquiv E M k a x ha).symm w =
      cxAltRealPull (cxRealChartD E M a x).toLinearMap w := rfl

theorem cx_actual_native_alt_chart_coordinates_injective (k : ℕ) (a x : M)
    (ha : x ∈ (chartAt E a).source) :
    Function.Injective (cxNativeAtlasCoordinates (k := k) E M a x) :=
  (cxActualNativeAltChartEquiv E M k a x ha).injective

end

#print axioms cxActualNativeAltChartEquiv
#print axioms cx_actual_native_alt_chart_equiv_forward
#print axioms cx_actual_native_alt_chart_equiv_inverse
#print axioms cx_actual_native_alt_chart_coordinates_injective

end CannasHarness.Chapter14ActualComplexification
