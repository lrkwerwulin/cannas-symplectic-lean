import CannasHarness.Chapter14ActualComplexAtlasDerivativeOverlap
import CannasHarness.Chapter14ActualManifoldTypePullback

/-!
# The original native type projections in two actual complex charts

Induce the real tangent J using a genuine chart differential, and show it
is the same operator through any of the chosen overlapping charts. The
transition derivative is the actual holomorphic derivative restricted to
ℝ. Under its true scalar extension the exact AQ/AR complexified type
projection commutes, including for coordinate realizations of one form.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1100000
noncomputable section

open Set Function ChartedSpace
open scoped ContDiff Manifold
namespace CannasHarness.Chapter14ActualComplexification

section Atlas
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]

local notation "IR" => 𝓘(ℝ,E)
local notation "IC" => 𝓘(ℂ,E)

variable [IsManifold 𝓘(ℂ,E) 1 M]

def cxInducedComplexAtlasJ (x : M) : TangentSpace IR x →L[ℝ] TangentSpace IR x :=
  (cxRealChartDInv E M x x).comp ((cxAtlasModelJ E).comp (cxRealChartD E M x x))

theorem cx_complex_chart_induces_same_native_J (a x : M) (ha : x ∈ (chartAt E a).source)
    (v : TangentSpace IR x) :
    cxRealChartD E M a x (cxInducedComplexAtlasJ E M x v) =
      cxAtlasModelJ E (cxRealChartD E M a x v) := by
  let A := cxRealChartD E M a x
  let B := cxRealChartD E M x x
  let C := cxRealChartDInv E M x x
  have hl : C (B v) = v :=
    DFunLike.congr_fun (cx_real_chart_deriv_left E M x x (mem_chart_source E x)) v
  have h := cx_chart_overlap_real_linear_commutes_J E M x a x (mem_chart_source E x) ha (B v)
  change A (C (cxAtlasModelJ E (B v))) = cxAtlasModelJ E (A (C (B v))) at h
  rw [hl] at h
  exact h

theorem cx_complex_chart_inverse_induces_same_native_J (a x : M)
    (ha : x ∈ (chartAt E a).source) (v : TangentSpace IR x) :
    cxInducedComplexAtlasJ E M x v =
      cxRealChartDInv E M a x (cxAtlasModelJ E (cxRealChartD E M a x v)) := by
  let D := cxNativeRealChartDerivEquiv E M a x ha
  apply D.injective
  change cxRealChartD E M a x (cxInducedComplexAtlasJ E M x v) =
    cxRealChartD E M a x (cxRealChartDInv E M a x (cxAtlasModelJ E (cxRealChartD E M a x v)))
  rw [cx_complex_chart_induces_same_native_J E M a x ha]
  exact (DFunLike.congr_fun (cx_real_chart_deriv_right E M a x ha) _).symm

theorem cx_induced_complex_atlas_J_square (x : M) (v : TangentSpace IR x) :
    cxInducedComplexAtlasJ E M x (cxInducedComplexAtlasJ E M x v) = -v := by
  let D := cxNativeRealChartDerivEquiv E M x x (mem_chart_source E x)
  apply D.injective
  change cxRealChartD E M x x (cxInducedComplexAtlasJ E M x (cxInducedComplexAtlasJ E M x v)) =
    cxRealChartD E M x x (-v)
  rw [cx_complex_chart_induces_same_native_J E M x x (mem_chart_source E x),
    cx_complex_chart_induces_same_native_J E M x x (mem_chart_source E x),
    cx_atlas_model_J_square, map_neg]

def cxNativeAtlasCoordinates {k : ℕ} (a x : M) (w : cxNativePointAlt E M k x) :
    ActualAlt (Fin k) (Cx E) :=
  cxAltRealPull (cxRealChartDInv E M a x).toLinearMap w

theorem cx_native_atlas_coordinates_overlap {k : ℕ} (a b x : M)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source)
    (w : cxNativePointAlt E M k x) :
    cxNativeAtlasCoordinates E M a x w =
      cxAltRealPull (fderiv ℝ (cxActualAtlasOverlap E M a b : E → E) (chartAt E a x)).toLinearMap
        (cxNativeAtlasCoordinates E M b x w) := by
  let A := cxRealChartDInv E M a x
  let B := cxRealChartDInv E M b x
  let D := cxRealChartD E M b x
  rw [cx_real_chart_overlap_fderiv E M a b x ha hb]
  change cxAltRealPull A.toLinearMap w =
    cxAltRealPull ((D.comp A).toLinearMap) (cxAltRealPull B.toLinearMap w)
  have h : B.toLinearMap.comp ((D.comp A).toLinearMap) = A.toLinearMap := by
    apply LinearMap.ext
    intro v
    change B (D (A v)) = A v
    exact DFunLike.congr_fun (cx_real_chart_deriv_left E M b x hb) (A v)
  rw [← LinearMap.comp_apply, ← cx_alt_real_pull_comp, h]

variable [FiniteDimensional ℝ E]

theorem cx_atlas_projection_commutes_actual_overlap {k : ℕ} (p : Fin (k+1))
    (a b x : M) (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source) :
    let P := cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) p
    let L := fderiv ℝ (cxActualAtlasOverlap E M a b : E → E) (chartAt E a x)
    P.comp (cxAltRealPull L.toLinearMap) = (cxAltRealPull L.toLinearMap).comp P :=
  cx_native_real_tangent_projection_natural E E (cxAtlasModelJ E) (cx_atlas_model_J_square E)
    (cxAtlasModelJ E) (cx_atlas_model_J_square E) _
    (cx_chart_overlap_true_fderiv_commutes_J E M a b x ha hb) p

theorem cx_atlas_projection_of_same_native_form_coherent {k : ℕ}
    (p : Fin (k+1)) (a b x : M)
    (ha : x ∈ (chartAt E a).source) (hb : x ∈ (chartAt E b).source)
    (w : cxNativePointAlt E M k x) :
    let P := cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) p
    let L := fderiv ℝ (cxActualAtlasOverlap E M a b : E → E) (chartAt E a x)
    P (cxNativeAtlasCoordinates E M a x w) =
      cxAltRealPull L.toLinearMap (P (cxNativeAtlasCoordinates E M b x w)) := by
  dsimp only
  rw [cx_native_atlas_coordinates_overlap E M a b x ha hb]
  exact DFunLike.congr_fun (cx_atlas_projection_commutes_actual_overlap E M p a b x ha hb)
    (cxNativeAtlasCoordinates E M b x w)

theorem cx_native_Q_projection_agrees_forward_chart {k : ℕ} (p : Fin (k+1))
    (a x : M) (ha : x ∈ (chartAt E a).source) :
    let Pm := cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) p
    let Px := cxNativeTypeProjection E (cxInducedComplexAtlasJ E M x : E →L[ℝ] E)
      (cx_induced_complex_atlas_J_square E M x) p
    Px.comp (cxAltRealPull (cxRealChartD E M a x).toLinearMap) =
      (cxAltRealPull (cxRealChartD E M a x).toLinearMap).comp Pm :=
  cx_native_real_tangent_projection_natural E E (cxInducedComplexAtlasJ E M x)
    (cx_induced_complex_atlas_J_square E M x) (cxAtlasModelJ E) (cx_atlas_model_J_square E)
    (cxRealChartD E M a x) (cx_complex_chart_induces_same_native_J E M a x ha) p

end Atlas

#print axioms cxInducedComplexAtlasJ
#print axioms cx_complex_chart_induces_same_native_J
#print axioms cx_complex_chart_inverse_induces_same_native_J
#print axioms cx_induced_complex_atlas_J_square
#print axioms cxNativeAtlasCoordinates
#print axioms cx_native_atlas_coordinates_overlap
#print axioms cx_atlas_projection_commutes_actual_overlap
#print axioms cx_atlas_projection_of_same_native_form_coherent
#print axioms cx_native_Q_projection_agrees_forward_chart

end CannasHarness.Chapter14ActualComplexification
