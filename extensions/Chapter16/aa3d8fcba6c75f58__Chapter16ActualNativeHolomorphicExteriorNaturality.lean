import CannasHarness.Chapter16ActualNativeHolomorphicNormPullback
import CannasHarness.Chapter14ActualNativeExteriorLinear

/-! Genuine all-degree d covariance follows by the literal cross-chart
norm identity, actual inverse coordinate equivalence, and real tensor
exhaustion. The complex-linear equality is on these same smooth fields. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1360000
noncomputable section

open Set Filter ChartedSpace Module
open scoped Manifold ContDiff TensorProduct Topology
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]
variable {k : ℕ}

local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)

theorem cx_actual_native_d_finite_holomorphic_pullback_field (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxNativeCoeffSections F N ∞ k) :
    (cxActualNativeSmoothExterior E M (cxActualNativePullbackSmooth E M F N g hg w)).val =
      cxNativeFieldPull E M F N g (cxActualNativeSmoothExterior F N w).val := by
  let BE := Basis.ofVectorSpace ℝ E
  let BF := Basis.ofVectorSpace ℝ F
  funext x
  let a := x
  let b := g x
  let z := chartAt E a x
  let G := cxActualMapInCharts E M F N g a b
  let L := fderiv ℝ G z
  let P := cxActualNativeSmoothExterior E M (cxActualNativePullbackSmooth E M F N g hg w)
  let Q := cxActualNativeSmoothExterior F N w
  have ha := mem_chart_source E x
  have hb := mem_chart_source F (g x)
  apply cx_actual_native_alt_chart_coordinates_injective E M (k+1) a x ha
  suffices h : cxActualAtlasFormInChart E M a P.val z =
    cxActualAtlasFormInChart E M a (cxNativeFieldPull E M F N g Q.val) z by
    unfold cxActualAtlasFormInChart at h
    rw [(chartAt E a).left_inv ha] at h
    exact h
  apply cx_actual_alt_ext_on_real_lifts BE
  intro v
  have hz := cx_actual_map_in_charts_point E M F N g a x b ha hb
  have hG : G z = chartAt F b (g x) := cx_actual_map_in_charts_value E M F N g a x b ha
  have H := DFunLike.congr_fun (cx_actual_native_d_finite_cross_chart_norm E M F N BE BF g hg
    w a b z hz) v
  change cxActualAtlasFormInChart E M a P.val z (fun i => realLift E (v i)) =
    cxActualAtlasFormInChart F N b Q.val (G z) (fun i => realLift F (L (v i))) at H
  rw [hG] at H
  rw [cx_actual_native_pullback_in_charts E M F N g hg Q.val a x b ha hb]
  exact H.trans (cx_alt_real_pull_tmul L.toLinearMap
    (cxActualAtlasFormInChart F N b Q.val (chartAt F b (g x))) (fun _ => 1) v).symm

theorem cx_actual_native_d_finite_holomorphic_pullback_bundled (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (w : cxNativeCoeffSections F N ∞ k) :
    cxActualNativeSmoothExterior E M (cxActualNativePullbackSmooth E M F N g hg w) =
      cxActualNativePullbackSmooth E M F N g hg (cxActualNativeSmoothExterior F N w) :=
  Subtype.ext (cx_actual_native_d_finite_holomorphic_pullback_field E M F N g hg w)

theorem cx_actual_native_d_finite_holomorphic_pullback_linear (g : M → N)
    (hg : ContMDiff IC JC ∞ g) :
    (cxActualNativeExteriorLinear E M k).comp (cxActualNativePullbackSmooth E M F N g hg) =
      (cxActualNativePullbackSmooth E M F N g hg).comp (cxActualNativeExteriorLinear F N k) := by
  apply LinearMap.ext
  intro w
  exact cx_actual_native_d_finite_holomorphic_pullback_bundled E M F N g hg w

end


#print axioms cx_actual_native_d_finite_holomorphic_pullback_field
#print axioms cx_actual_native_d_finite_holomorphic_pullback_bundled
#print axioms cx_actual_native_d_finite_holomorphic_pullback_linear

end CannasHarness.Chapter14ActualComplexification
