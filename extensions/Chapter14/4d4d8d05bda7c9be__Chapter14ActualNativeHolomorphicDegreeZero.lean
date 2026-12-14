import CannasHarness.Chapter14ActualNativeScalarCauchyRiemann

/-!
# Actual holomorphic scalar functions and the native degree-zero quotient

The scalar functions are smooth in the real chart coefficients and
complex differentiable on each genuine open complex chart. The actual
native bar-partial criterion detects precisely these functions. The
incoming boundary in bidegree (0,0) is zero.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1170000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

theorem cx_actual_native_bar_scalar_zero_iff_holomorphic_charts
    (w : cxActualNativeSmoothBidegree E M 0 0) :
    cxActualNativeDolbeaultDifferential E M 0 0 w = 0 ↔
      ∀ a : M, DifferentiableOn ℂ (cxActualNativeScalarInChart E M a
        (cxActualNativeZeroValue E M w.val)) (chartAt E a).target := by
  let B := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  have hr (a : M) (y : E) (hy : y ∈ (chartAt E a).target) :
      DifferentiableAt ℝ (cxActualNativeScalarInChart E M a
        (cxActualNativeZeroValue E M w.val)) y :=
    (((cx_actual_native_zero_smooth_iff E M w.val).mp w.property.1 a).contDiffAt
      ((chartAt E a).open_target.mem_nhds hy)).differentiableAt (by simp)
  constructor
  · intro h a y hy
    have hz : cxActualAtlasFormInChart E M a (cxActualNativeDolbeaultDifferential E M 0 0 w).val y = 0 := by
      rw [h]
      change cxActualNativeChartReadLinear E M a y (0 : cxNativeAltField E M 1) = 0
      exact map_zero _
    exact ((cx_actual_native_scalar_differentiable_iff_CR (hr a y hy)).mpr
      ((cx_actual_native_bar_scalar_chart_zero_iff_CR E M B a w y hy).mp hz)).differentiableWithinAt
  · intro h
    apply Subtype.ext
    funext x
    let e := chartAt E x
    have hs : x ∈ e.source := mem_chart_source E x
    have ht : e x ∈ e.target := e.map_source hs
    have hc := (h x (e x) ht).differentiableAt (e.open_target.mem_nhds ht)
    have H := (cx_actual_native_bar_scalar_chart_zero_iff_CR E M B x w (e x) ht).mpr
      ((cx_actual_native_scalar_differentiable_iff_CR (hr x (e x) ht)).mp hc)
    change cxNativeAtlasCoordinates E M x (e.symm (e x))
      ((cxActualNativeDolbeaultDifferential E M 0 0 w).val (e.symm (e x))) = 0 at H
    rw [e.left_inv hs] at H
    apply cx_actual_native_alt_chart_coordinates_injective E M 1 x x hs
    change cxNativeAtlasCoordinates E M x x ((cxActualNativeDolbeaultDifferential E M 0 0 w).val x) =
      cxAltRealPull (cxRealChartDInv E M x x).toLinearMap 0
    rw [map_zero]
    exact H

def cxActualNativeChartHolomorphicScalars : Submodule ℂ (M → ℂ) where
  carrier := {f | cxActualNativeScalarChartSmooth E M f ∧
    ∀ a : M, DifferentiableOn ℂ (cxActualNativeScalarInChart E M a f) (chartAt E a).target}
  zero_mem' := ⟨(cxActualNativeScalarChartSmoothSpace E M).zero_mem, fun _ => differentiableOn_const (0 : ℂ)⟩
  add_mem' hu hv := ⟨(cxActualNativeScalarChartSmoothSpace E M).add_mem hu.1 hv.1,
    fun a => (hu.2 a).add (hv.2 a)⟩
  smul_mem' c _ hu := ⟨(cxActualNativeScalarChartSmoothSpace E M).smul_mem c hu.1,
    fun a => (hu.2 a).const_smul c⟩

def cxActualNativeHolomorphicZeroCyclesEquiv :
    cxActualNativeChartHolomorphicScalars E M ≃ₗ[ℂ] cxActualNativeDolbeaultCycles E M 0 0 where
  toFun f :=
    let u := cxActualNativeSmoothScalarZeroEquiv E M ⟨f.val,f.property.1⟩
    ⟨u, (cx_actual_native_bar_scalar_zero_iff_holomorphic_charts E M u).mpr f.property.2⟩
  invFun u := ⟨cxActualNativeZeroValue E M u.val.val,
    ⟨(cx_actual_native_zero_smooth_iff E M u.val.val).mp u.val.property.1,
      (cx_actual_native_bar_scalar_zero_iff_holomorphic_charts E M u.val).mp u.property⟩⟩
  map_add' _ _ := Subtype.ext (Subtype.ext rfl)
  map_smul' _ _ := Subtype.ext (Subtype.ext rfl)
  left_inv _ := Subtype.ext rfl
  right_inv u := Subtype.ext (Subtype.ext ((cxActualNativeScalarZeroLinearEquiv E M).right_inv u.val.val))

def cxActualNativeZeroCycleClassEquiv :
    cxActualNativeDolbeaultCycles E M 0 0 ≃ₗ[ℂ] cxActualNativeDolbeaultCohomology E M 0 0 :=
  LinearEquiv.ofBijective (cxActualNativeDolbeaultClass E M 0 0)
    ⟨fun u v h => Subtype.ext ((cx_actual_native_dolbeault_zero_degree_class_eq_iff E M u v).mp h),
      cx_actual_native_dolbeault_class_surjective E M 0 0⟩

def cxActualNativeHolomorphicDegreeZeroEquiv :
    cxActualNativeChartHolomorphicScalars E M ≃ₗ[ℂ] cxActualNativeDolbeaultCohomology E M 0 0 :=
  (cxActualNativeHolomorphicZeroCyclesEquiv E M).trans (cxActualNativeZeroCycleClassEquiv E M)

theorem cx_actual_native_holomorphic_degree_zero_class
    (f : cxActualNativeChartHolomorphicScalars E M) :
    cxActualNativeHolomorphicDegreeZeroEquiv E M f =
      cxActualNativeDolbeaultClass E M 0 0 (cxActualNativeHolomorphicZeroCyclesEquiv E M f) := rfl

end

#print axioms cx_actual_native_bar_scalar_zero_iff_holomorphic_charts
#print axioms cxActualNativeChartHolomorphicScalars
#print axioms cxActualNativeHolomorphicZeroCyclesEquiv
#print axioms cxActualNativeZeroCycleClassEquiv
#print axioms cxActualNativeHolomorphicDegreeZeroEquiv

end CannasHarness.Chapter14ActualComplexification
