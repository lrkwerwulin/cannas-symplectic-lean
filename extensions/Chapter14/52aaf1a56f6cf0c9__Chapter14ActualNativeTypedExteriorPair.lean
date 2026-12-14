import CannasHarness.Chapter14ActualNativeExteriorTypeProjection

/-!
# The two genuine smooth type components of the native exterior

An input with p positive and k-p negative slots has only the two
indicated output grades. The chart result is transported to the exact
native field through the injective actual tangent coordinate map.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {k : ℕ} {p : Fin (k+1)}

/-- The actual intrinsic projection to (p+1,k-p), on the chosen type submodule. -/
def cxActualNativePartial (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxNativeCoeffTypeSections E M ∞ (k+1) p.succ :=
  cxActualNativeTypedExteriorProjection E M p.succ w

/-- The actual intrinsic projection to (p,k-p+1), on the chosen type submodule. -/
def cxActualNativeBarPartial (w : cxNativeCoeffTypeSections E M ∞ k p) :
    cxNativeCoeffTypeSections E M ∞ (k+1) p.castSucc :=
  cxActualNativeTypedExteriorProjection E M p.castSucc w

variable {κ : Type*} [Fintype κ]

theorem cx_actual_native_typed_exterior_pair_true_chart (B : Basis κ ℂ (Cx E))
    (a : M) (w : cxNativeCoeffTypeSections E M ∞ k p) (y : E)
    (hy : y ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E M a (cxActualNativePartial E M w).val y =
        (cxActualChartExteriorTypeComponents E M B p a w y).2.val ∧
    cxActualAtlasFormInChart E M a (cxActualNativeBarPartial E M w).val y =
        (cxActualChartExteriorTypeComponents E M B p a w y).1.val :=
  ⟨cx_actual_native_typed_exterior_projected_chart E M B p.succ a w y hy,
    cx_actual_native_typed_exterior_projected_chart E M B p.castSucc a w y hy⟩

theorem cx_actual_native_typed_exterior_is_sum (w : cxNativeCoeffTypeSections E M ∞ k p) :
    (cxActualNativeExteriorOnPure E M w).val =
      (cxActualNativeBarPartial E M w).val + (cxActualNativePartial E M w).val := by
  funext x
  let B := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  have hx : x ∈ (chartAt E x).source := mem_chart_source E x
  apply cx_actual_native_alt_chart_coordinates_injective E M (k+1) x x hx
  change cxNativeAtlasCoordinates E M x x ((cxActualNativeExteriorOnPure E M w).val x) =
    cxNativeAtlasCoordinates E M x x
      ((cxActualNativeTypedExteriorProjection E M p.castSucc w).val x +
        (cxActualNativeTypedExteriorProjection E M p.succ w).val x)
  change _ = cxAltRealPull (cxRealChartDInv E M x x).toLinearMap (_ + _)
  rw [map_add]
  change _ = cxNativeAtlasCoordinates E M x x ((cxActualNativeTypedExteriorProjection E M p.castSucc w).val x) +
    cxNativeAtlasCoordinates E M x x ((cxActualNativeTypedExteriorProjection E M p.succ w).val x)
  rw [cx_actual_native_typed_exterior_coordinates E M B x x hx w,
    cx_actual_native_typed_exterior_projected_point E M B p.castSucc x x hx w,
    cx_actual_native_typed_exterior_projected_point E M B p.succ x x hx w]
  exact cx_actual_chart_exterior_two_types_exact E M B p x w ((chartAt E x).map_source hx)

theorem cx_actual_native_typed_exterior_other_true_chart_zero (B : Basis κ ℂ (Cx E))
    (a : M) (w : cxNativeCoeffTypeSections E M ∞ k p) (y : E)
    (hy : y ∈ (chartAt E a).target) (r : Fin (k+2)) (hr₀ : r ≠ p.castSucc) (hr₁ : r ≠ p.succ) :
    cxActualAtlasFormInChart E M a (cxActualNativeTypedExteriorProjection E M r w).val y = 0 := by
  rw [cx_actual_native_typed_exterior_projected_chart E M B r a w y hy]
  exact cx_actual_chart_typed_exterior_other_projections_zero E M B p a w hy r
    (fun h => hr₀ (Fin.ext h)) (fun h => hr₁ (Fin.ext h))

theorem cx_actual_native_typed_exterior_other_zero (w : cxNativeCoeffTypeSections E M ∞ k p)
    (r : Fin (k+2)) (hr₀ : r ≠ p.castSucc) (hr₁ : r ≠ p.succ) :
    cxActualNativeTypedExteriorProjection E M r w = 0 := by
  apply Subtype.ext
  funext x
  let B := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  let e := chartAt E x
  have hx : x ∈ e.source := mem_chart_source E x
  have H := cx_actual_native_typed_exterior_other_true_chart_zero E M B x w (e x)
    (e.map_source hx) r hr₀ hr₁
  change cxNativeAtlasCoordinates E M x (e.symm (e x))
    ((cxActualNativeTypedExteriorProjection E M r w).val (e.symm (e x))) = 0 at H
  rw [e.left_inv hx] at H
  apply cx_actual_native_alt_chart_coordinates_injective E M (k+1) x x hx
  change cxNativeAtlasCoordinates E M x x ((cxActualNativeTypedExteriorProjection E M r w).val x) =
    cxAltRealPull (cxRealChartDInv E M x x).toLinearMap 0
  rw [map_zero]
  exact H

end

#print axioms cxActualNativePartial
#print axioms cxActualNativeBarPartial
#print axioms cx_actual_native_typed_exterior_pair_true_chart
#print axioms cx_actual_native_typed_exterior_is_sum
#print axioms cx_actual_native_typed_exterior_other_true_chart_zero
#print axioms cx_actual_native_typed_exterior_other_zero

end CannasHarness.Chapter14ActualComplexification
