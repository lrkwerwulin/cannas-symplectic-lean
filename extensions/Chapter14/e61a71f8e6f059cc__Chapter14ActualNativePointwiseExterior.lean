import CannasHarness.Chapter14ActualNativeAltChartEquivalence
import CannasHarness.Chapter14ActualLocalSignedExteriorOverlapEquality
import CannasHarness.Chapter14ActualComplexAtlasSmoothTypeSplit

/-!
# The chartAt pointwise exterior of the same native smooth field

In each fibre use the actual center chart and pull its already proved
signed exterior back to the native tangent. The actual AS derivative
and AY overlap identity identify this with every genuine chart choice.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1080000
noncomputable section

open Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

variable {κ : Type*} [Fintype κ] {k : ℕ}

def cxActualNativeExteriorAtAnchor (B : Basis κ ℂ (Cx E))
    (a x : M) (w : cxNativeCoeffSections E M ∞ k) : cxNativePointAlt E M (k+1) x :=
  cxAltRealPull (cxRealChartD E M a x).toLinearMap
    (cxActualChartSignedExterior E M B a w.val (chartAt E a x))

def cxActualNativeExteriorField (w : cxNativeCoeffSections E M ∞ k) :
    cxNativeAltField E M (k+1) :=
  fun x => cxActualNativeExteriorAtAnchor E M ((Basis.ofVectorSpace ℝ E).baseChange ℂ) x x w

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem cx_actual_native_exterior_at_center (w : cxNativeCoeffSections E M ∞ k) (x : M) :
    cxActualNativeExteriorField E M w x = cxAltRealPull (cxRealChartD E M x x).toLinearMap
      (cxActualChartSignedExterior E M ((Basis.ofVectorSpace ℝ E).baseChange ℂ)
        x w.val (chartAt E x x)) := rfl

theorem cx_actual_native_exterior_coordinates (B : Basis κ ℂ (Cx E)) (a x : M)
    (ha : x ∈ (chartAt E a).source) (w : cxNativeCoeffSections E M ∞ k) :
    cxNativeAtlasCoordinates E M a x (cxActualNativeExteriorField E M w x) =
      cxActualChartSignedExterior E M B a w.val (chartAt E a x) := by
  let g := cxActualAtlasOverlap E M a x
  let D := cxRealChartD E M x x
  let A := cxRealChartDInv E M a x
  let B₀ := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  let L := cxActualChartSignedExterior E M B₀ x w.val (chartAt E x x)
  have hcenter : x ∈ (chartAt E x).source := mem_chart_source E x
  have hsource : chartAt E a x ∈ g.source :=
    cx_actual_atlas_overlap_point E M a x x ha hcenter
  have hx : g (chartAt E a x) = chartAt E x x := by
    change chartAt E x ((chartAt E a).symm (chartAt E a x)) = chartAt E x x
    rw [(chartAt E a).left_inv ha]
  have H := cx_actual_signed_exterior_overlap_equality_arbitrary_bases E M B B₀
    a x w.val w.property (chartAt E a x) hsource
  change cxActualChartSignedExterior E M B a w.val (chartAt E a x) =
    cxAltRealPull (fderiv ℝ (g : E → E) (chartAt E a x)).toLinearMap
      (cxActualChartSignedExterior E M B₀ x w.val (g (chartAt E a x))) at H
  rw [hx, cx_real_chart_overlap_fderiv E M a x x ha hcenter] at H
  change cxAltRealPull A.toLinearMap (cxAltRealPull D.toLinearMap L) = _
  rw [← LinearMap.comp_apply, ← cx_alt_real_pull_comp]
  exact H.symm

theorem cx_actual_native_exterior_independent_of_anchor (B : Basis κ ℂ (Cx E)) (a x : M)
    (ha : x ∈ (chartAt E a).source) (w : cxNativeCoeffSections E M ∞ k) :
    cxActualNativeExteriorField E M w x = cxActualNativeExteriorAtAnchor E M B a x w := by
  let e := cxActualNativeAltChartEquiv E M (k+1) a x ha
  have H : e (cxActualNativeExteriorField E M w x) =
      cxActualChartSignedExterior E M B a w.val (chartAt E a x) :=
    cx_actual_native_exterior_coordinates E M B a x ha w
  have h' := congrArg e.symm H
  rwa [LinearEquiv.symm_apply_apply] at h'

end

#print axioms cxActualNativeExteriorAtAnchor
#print axioms cxActualNativeExteriorField
#print axioms cx_actual_native_exterior_at_center
#print axioms cx_actual_native_exterior_coordinates
#print axioms cx_actual_native_exterior_independent_of_anchor

end CannasHarness.Chapter14ActualComplexification
