import CannasHarness.Chapter14ActualNativePointwiseExterior

/-!
# Genuine chart-target equality and uniqueness of the native field

The actual pointwise exterior gives the local signed exterior on every
true open chart target. A candidate need only match in one genuine chart
around each point to be the same native field.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 990000
noncomputable section

open Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ] {k : ℕ}

theorem cx_actual_native_exterior_true_chart_target (B : Basis κ ℂ (Cx E)) (a : M)
    (w : cxNativeCoeffSections E M ∞ k) (y : E) (hy : y ∈ (chartAt E a).target) :
    cxActualAtlasFormInChart E M a (cxActualNativeExteriorField E M w) y =
      cxActualChartSignedExterior E M B a w.val y := by
  let x := (chartAt E a).symm y
  have hx : x ∈ (chartAt E a).source := (chartAt E a).map_target hy
  have H := cx_actual_native_exterior_coordinates E M B a x hx w
  rw [(chartAt E a).right_inv hy] at H
  exact H

theorem cx_actual_native_exterior_unique_from_one_chart_per_point (B : Basis κ ℂ (Cx E))
    (w : cxNativeCoeffSections E M ∞ k) (η : cxNativeAltField E M (k+1))
    (h : ∀ x : M, ∃ a : M, x ∈ (chartAt E a).source ∧
      cxNativeAtlasCoordinates E M a x (η x) =
        cxActualChartSignedExterior E M B a w.val (chartAt E a x)) :
    η = cxActualNativeExteriorField E M w := by
  funext x
  obtain ⟨a,ha,hlocal⟩ := h x
  exact (cx_actual_native_alt_chart_coordinates_injective E M (k+1) a x ha)
    (hlocal.trans (cx_actual_native_exterior_coordinates E M B a x ha w).symm)

theorem cx_actual_native_exterior_unique_chart_target (B : Basis κ ℂ (Cx E))
    (w : cxNativeCoeffSections E M ∞ k) :
    ∃! η : cxNativeAltField E M (k+1),
      ∀ (a : M) (y : E), y ∈ (chartAt E a).target →
        cxActualAtlasFormInChart E M a η y = cxActualChartSignedExterior E M B a w.val y := by
  refine ⟨cxActualNativeExteriorField E M w,
    fun a y hy => cx_actual_native_exterior_true_chart_target E M B a w y hy, ?_⟩
  intro η h
  apply cx_actual_native_exterior_unique_from_one_chart_per_point E M B w η
  intro x
  let e := chartAt E x
  have hs : x ∈ e.source := mem_chart_source E x
  have hb := h x (e x) (e.map_source hs)
  change cxNativeAtlasCoordinates E M x (e.symm (e x)) (η (e.symm (e x))) =
    cxActualChartSignedExterior E M B x w.val (e x) at hb
  rw [e.left_inv hs] at hb
  exact ⟨x,hs,hb⟩

end

#print axioms cx_actual_native_exterior_true_chart_target
#print axioms cx_actual_native_exterior_unique_from_one_chart_per_point
#print axioms cx_actual_native_exterior_unique_chart_target

end CannasHarness.Chapter14ActualComplexification
