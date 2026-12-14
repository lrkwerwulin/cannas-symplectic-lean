import CannasHarness.Chapter14ActualNativeCrossMovingOneDerivative
import CannasHarness.Chapter14ActualNativeHolomorphicOneProjections

/-!
# Actual native holomorphic exterior pullback in degree one

The intrinsic equality is obtained from the same two genuine charts,
the literal differential pullback and exhaustion by real tensor
lifts. Only after that equality do the native degree-two projections
give the two genuine typed exterior identities on one-forms.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open ChartedSpace Module
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section Exterior
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)

theorem cx_actual_native_d_one_holomorphic_pullback (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxNativeCoeffSections F N ∞ 1) :
    (cxActualNativeSmoothExterior E M (cxActualNativePullbackOne E M F N g hg w)).val =
      cxNativeFieldPull E M F N g (cxActualNativeSmoothExterior F N w).val := by
  let BE := Basis.ofVectorSpace ℝ E
  let BF := Basis.ofVectorSpace ℝ F
  funext x
  let a := x
  let b := g x
  let z := chartAt E a x
  let G := cxActualMapInCharts E M F N g a b
  let L := fderiv ℝ G z
  let P := cxActualNativeSmoothExterior E M (cxActualNativePullbackOne E M F N g hg w)
  let Q := cxActualNativeSmoothExterior F N w
  have ha := mem_chart_source E x
  have hb := mem_chart_source F (g x)
  apply cx_actual_native_alt_chart_coordinates_injective E M 2 a x ha
  suffices h : cxActualAtlasFormInChart E M a P.val z =
    cxActualAtlasFormInChart E M a (cxNativeFieldPull E M F N g Q.val) z by
    unfold cxActualAtlasFormInChart at h
    rw [(chartAt E a).left_inv ha] at h
    exact h
  apply cx_actual_alt_ext_on_real_lifts BE
  intro v
  have hz := cx_actual_map_in_charts_point E M F N g a x b ha hb
  have hG : G z = chartAt F b (g x) := cx_actual_map_in_charts_value E M F N g a x b ha
  have H := cx_actual_native_d_one_cross_chart E M F N BE BF g hg w a b z hz v
  change cxActualAtlasFormInChart E M a P.val z (fun i => realLift E (v i)) =
    cxActualAtlasFormInChart F N b Q.val (G z) (fun i => realLift F (L (v i))) at H
  rw [hG] at H
  rw [cx_actual_native_pullback_in_charts E M F N g hg Q.val a x b ha hb]
  exact H.trans (cx_alt_real_pull_tmul L.toLinearMap
    (cxActualAtlasFormInChart F N b Q.val (chartAt F b (g x))) (fun _ => 1) v).symm

theorem cx_actual_native_d_one_projection_holomorphic_pullback (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (p : Fin 2) (r : Fin 3)
    (w : cxNativeCoeffTypeSections F N ∞ 1 p) :
    (cxActualNativeTypedExteriorProjection E M r
      (cxActualNativePullbackOneType E M F N g hg p w)).val =
      cxNativeFieldPull E M F N g (cxActualNativeTypedExteriorProjection F N r w).val := by
  let u : cxNativeCoeffSections F N ∞ 1 := ⟨w.val, w.property.1⟩
  let P := cxActualNativeSmoothExterior E M (cxActualNativePullbackOne E M F N g hg u)
  let Q := cxActualNativeSmoothExterior F N u
  change cxActualAtlasFieldProjection E M r P.val =
    cxNativeFieldPull E M F N g (cxActualAtlasFieldProjection F N r Q.val)
  have H : P.val = cxNativeFieldPull E M F N g Q.val :=
    cx_actual_native_d_one_holomorphic_pullback E M F N g hg u
  rw [H]
  exact cx_native_field_projection_natural E M F N
    (cxInducedComplexAtlasJ E M) (cxInducedComplexAtlasJ F N)
    (cx_induced_complex_atlas_J_square E M) (cx_induced_complex_atlas_J_square F N)
    g (cx_actual_holomorphic_mfderiv_commutes_native_J E M F N g hg) r Q.val

theorem cx_actual_native_d_one_typed_holomorphic_pullback (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (p : Fin 2) (w : cxNativeCoeffTypeSections F N ∞ 1 p) :
    (cxActualNativePartial E M (cxActualNativePullbackOneType E M F N g hg p w)).val =
      cxNativeFieldPull E M F N g (cxActualNativePartial F N w).val ∧
    (cxActualNativeBarPartial E M (cxActualNativePullbackOneType E M F N g hg p w)).val =
      cxNativeFieldPull E M F N g (cxActualNativeBarPartial F N w).val :=
  ⟨cx_actual_native_d_one_projection_holomorphic_pullback E M F N g hg p p.succ w,
   cx_actual_native_d_one_projection_holomorphic_pullback E M F N g hg p p.castSucc w⟩

end Exterior

#print axioms cx_actual_native_d_one_holomorphic_pullback
#print axioms cx_actual_native_d_one_projection_holomorphic_pullback
#print axioms cx_actual_native_d_one_typed_holomorphic_pullback

end CannasHarness.Chapter14ActualComplexification
