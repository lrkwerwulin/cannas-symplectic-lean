import CannasHarness.Chapter14ActualNativeSmoothOnePullback

/-!
# Actual degree-one types and their projections commute with pullback

The true underlying manifold differential intertwines the two induced
complex structures. The original degree-one type submodules and their
actual intrinsic projections now commute with the literal smooth
pullback. The exterior derivative on degree one is not considered.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open ChartedSpace Module
open scoped ContDiff Manifold TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section Map
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)
local notation "IR" => 𝓘(ℝ,E)
local notation "JR" => 𝓘(ℝ,F)

theorem cx_actual_holomorphic_mfderiv_commutes_native_J
    (g : M → N) (hg : ContMDiff IC JC ∞ g) (x : M) (v : TangentSpace IR x) :
    mfderiv IR JR g x (cxInducedComplexAtlasJ E M x v) =
      cxInducedComplexAtlasJ F N (g x) (mfderiv IR JR g x v) := by
  let a := x
  let b := g x
  let A := cxRealChartD E M a x
  let B := cxRealChartD F N b (g x)
  let C := mfderiv IR JR g x
  let D := cxRealChartDInv E M a x
  let L := fderiv ℝ (cxActualMapInCharts E M F N g a b) (chartAt E a x)
  have ha : x ∈ (chartAt E a).source := mem_chart_source E x
  have hb : g x ∈ (chartAt F b).source := mem_chart_source F (g x)
  have hL : L = B.comp (C.comp D) :=
    cx_actual_holomorphic_map_chart_real_deriv E M F N g hg a x b ha hb
  have hδ (u : TangentSpace IR x) : L (A u) = B (C u) := by
    have hu : D (A u) = u := DFunLike.congr_fun (cx_real_chart_deriv_left E M a x ha) u
    rw [hL]
    change B (C (D (A u))) = B (C u)
    rw [hu]
  apply (cxNativeRealChartDerivEquiv F N b (g x) hb).injective
  change B (C (cxInducedComplexAtlasJ E M x v)) =
    B (cxInducedComplexAtlasJ F N (g x) (C v))
  rw [← hδ (cxInducedComplexAtlasJ E M x v)]
  change L (cxRealChartD E M a x (cxInducedComplexAtlasJ E M x v)) =
    cxRealChartD F N b (g x) (cxInducedComplexAtlasJ F N (g x) (C v))
  rw [cx_complex_chart_induces_same_native_J E M a x ha,
    cx_complex_chart_induces_same_native_J F N b (g x) hb]
  change L (Complex.I • A v) = Complex.I • B (C v)
  rw [← hδ v]
  exact cx_actual_holomorphic_map_chart_real_commutes_I E M F N g hg a b
    (cx_actual_map_in_charts_point E M F N g a x b ha hb) (A v)

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

theorem cx_actual_native_one_intrinsic_projection_pullback (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (p : Fin 2) (w : cxNativeAltField F N 1) :
    cxActualAtlasFieldProjection E M p (cxNativeFieldPull E M F N g w) =
      cxNativeFieldPull E M F N g (cxActualAtlasFieldProjection F N p w) :=
  cx_native_field_projection_natural E M F N
    (cxInducedComplexAtlasJ E M) (cxInducedComplexAtlasJ F N)
    (cx_induced_complex_atlas_J_square E M) (cx_induced_complex_atlas_J_square F N)
    g (cx_actual_holomorphic_mfderiv_commutes_native_J E M F N g hg) p w

theorem cx_actual_native_one_pull_preserves_grade (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (p : Fin 2) (w : cxNativeCoeffTypeSections F N ∞ 1 p) (x : M) :
    cxNativeFieldPull E M F N g w.val x ∈
      cxNativeExactGrade E (cxInducedComplexAtlasJ E M x : E →L[ℝ] E) p := by
  have hF : cxActualAtlasFieldProjection F N p w.val = w.val := by
    funext y
    exact (cx_actual_type_projection_eq_self_iff F (cxInducedComplexAtlasJ F N y)
      (cx_induced_complex_atlas_J_square F N y) p (w.val y)).mpr (w.property.2 y)
  have H := cx_actual_native_one_intrinsic_projection_pullback E M F N g hg p w.val
  rw [hF] at H
  exact (cx_actual_type_projection_eq_self_iff E (cxInducedComplexAtlasJ E M x)
    (cx_induced_complex_atlas_J_square E M x) p (cxNativeFieldPull E M F N g w.val x)).mp
      (congrFun H x)

def cxActualNativePullbackOneType (g : M → N) (hg : ContMDiff IC JC ∞ g) (p : Fin 2) :
    cxNativeCoeffTypeSections F N ∞ 1 p →ₗ[ℂ] cxNativeCoeffTypeSections E M ∞ 1 p where
  toFun w := ⟨cxNativeFieldPull E M F N g w.val,
    ⟨cx_actual_native_smooth_one_pullback E M F N g hg ⟨w.val,w.property.1⟩,
      cx_actual_native_one_pull_preserves_grade E M F N g hg p w⟩⟩
  map_add' u v := by
    apply Subtype.ext
    funext x
    exact map_add (cxAltRealPull (mfderiv IR JR g x).toLinearMap) (u.val (g x)) (v.val (g x))
  map_smul' c u := by
    apply Subtype.ext
    funext x
    exact map_smul (cxAltRealPull (mfderiv IR JR g x).toLinearMap) c (u.val (g x))

theorem cx_actual_native_one_typed_projection_pullback (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (p : Fin 2) (w : cxNativeCoeffSections F N ∞ 1) :
    cxNativeCoeffTypeProjection E M p (cxActualNativePullbackOne E M F N g hg w) =
      cxActualNativePullbackOneType E M F N g hg p (cxNativeCoeffTypeProjection F N p w) :=
  Subtype.ext (cx_actual_native_one_intrinsic_projection_pullback E M F N g hg p w.val)

end Map

#print axioms cx_actual_holomorphic_mfderiv_commutes_native_J
#print axioms cx_actual_native_one_intrinsic_projection_pullback
#print axioms cx_actual_native_one_pull_preserves_grade
#print axioms cxActualNativePullbackOneType
#print axioms cx_actual_native_one_typed_projection_pullback

end CannasHarness.Chapter14ActualComplexification
