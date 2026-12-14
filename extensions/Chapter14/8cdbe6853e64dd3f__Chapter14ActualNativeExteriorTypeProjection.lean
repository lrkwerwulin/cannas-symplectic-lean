import CannasHarness.Chapter14ActualNativeSmoothExterior
import CannasHarness.Chapter14ActualChartExteriorTypeSupport

/-!
# Smooth typed projections of the actual native exterior

The genuine coefficient-smooth exterior is taken on the same dependent
complexified tangent field. The native projector has the actual model
projection in every true complex chart, using the very same exterior's
signed expression there.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : ℕ} {p : Fin (k+1)}

def cxActualNativeExteriorOnPure (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxNativeCoeffSections E M ∞ (k+1) :=
  cxActualNativeSmoothExterior E M ⟨w.val,w.property.1⟩

def cxActualNativeTypedExteriorProjection (r : Fin (k+2))
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxNativeCoeffTypeSections E M ∞ (k+1) r :=
  cxNativeCoeffTypeProjection E M r (cxActualNativeExteriorOnPure E M w)

variable {κ : Type*} [Fintype κ]

theorem cx_actual_native_typed_exterior_coordinates (B : Basis κ ℂ (Cx E))
    (a x : M) (ha : x ∈ (chartAt E a).source) (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxNativeAtlasCoordinates E M a x ((cxActualNativeExteriorOnPure E M w).val x) =
      cxActualChartSignedExterior E M B a w.val (chartAt E a x) :=
  cx_actual_native_exterior_coordinates E M B a x ha ⟨w.val,w.property.1⟩

theorem cx_actual_native_typed_exterior_projected_point (B : Basis κ ℂ (Cx E))
    (r : Fin (k+2)) (a x : M) (ha : x ∈ (chartAt E a).source)
    (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxNativeAtlasCoordinates E M a x ((cxActualNativeTypedExteriorProjection E M r w).val x) =
      cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) r
        (cxActualChartSignedExterior E M B a w.val (chartAt E a x)) := by
  calc
    _ = cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) r
        (cxNativeAtlasCoordinates E M a x ((cxActualNativeExteriorOnPure E M w).val x)) :=
      cx_intrinsic_projected_form_chart E M r a x ha (cxActualNativeExteriorOnPure E M w).val
    _ = _ := congrArg (cxNativeTypeProjection E (cxAtlasModelJ E)
      (cx_atlas_model_J_square E) r) (cx_actual_native_typed_exterior_coordinates E M B a x ha w)

theorem cx_actual_native_typed_exterior_projected_chart (B : Basis κ ℂ (Cx E))
    (r : Fin (k+2)) (a : M) (w : cxNativeCoeffTypeSections E M ∞ k p)
    (y : E) (hy : y ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E M a (cxActualNativeTypedExteriorProjection E M r w).val y =
      cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) r
        (cxActualChartSignedExterior E M B a w.val y) := by
  let x := (chartAt E a).symm y
  have hx : x ∈ (chartAt E a).source := (chartAt E a).map_target hy
  have H := cx_actual_native_typed_exterior_projected_point E M B r a x hx w
  rw [(chartAt E a).right_inv hy] at H
  exact H

end

#print axioms cxActualNativeExteriorOnPure
#print axioms cxActualNativeTypedExteriorProjection
#print axioms cx_actual_native_typed_exterior_coordinates
#print axioms cx_actual_native_typed_exterior_projected_point
#print axioms cx_actual_native_typed_exterior_projected_chart

end CannasHarness.Chapter14ActualComplexification
