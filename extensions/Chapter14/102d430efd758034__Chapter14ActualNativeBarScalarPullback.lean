import CannasHarness.Chapter14ActualNativeSmoothZeroPullback

/-!
# Holomorphic pullback commutes with the actual native bar-partial of functions

Source and target charts are those of the original complex manifolds.
The bar output is compared with the literal mfderiv pullback. No pullback
on a higher Dolbeault complex or quotient is asserted here.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open Set Function ChartedSpace Module
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section Chart
variable (E M F N : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [TopologicalSpace N] [ChartedSpace F N] [IsManifold 𝓘(ℂ,F) ∞ N]

local notation "IR" => 𝓘(ℝ,E)
local notation "JR" => 𝓘(ℝ,F)
local notation "IC" => 𝓘(ℂ,E)
local notation "JC" => 𝓘(ℂ,F)

theorem cx_actual_native_pullback_in_charts {k : ℕ} (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxNativeAltField F N k) (a x : M) (b : N)
    (ha : x ∈ (chartAt E a).source) (hb : g x ∈ (chartAt F b).source) :
    cxActualAtlasFormInChart E M a (cxNativeFieldPull E M F N g w) (chartAt E a x) =
      cxAltRealPull (fderiv ℝ (cxActualMapInCharts E M F N g a b) (chartAt E a x)).toLinearMap
        (cxActualAtlasFormInChart F N b w (chartAt F b (g x))) := by
  let A := cxRealChartDInv E M a x
  let B := cxRealChartDInv F N b (g x)
  let D := cxRealChartD F N b (g x)
  let C := mfderiv IR JR g x
  let L := fderiv ℝ (cxActualMapInCharts E M F N g a b) (chartAt E a x)
  have hL : L = D.comp (C.comp A) := cx_actual_holomorphic_map_chart_real_deriv E M F N g hg a x b ha hb
  have hB : B.comp D = ContinuousLinearMap.id ℝ (TangentSpace JR (g x)) :=
    cx_real_chart_deriv_left F N b (g x) hb
  unfold cxActualAtlasFormInChart
  rw [(chartAt E a).left_inv ha, (chartAt F b).left_inv hb]
  change ((cxAltRealPull A.toLinearMap).comp (cxAltRealPull C.toLinearMap)) (w (g x)) =
    ((cxAltRealPull L.toLinearMap).comp (cxAltRealPull B.toLinearMap)) (w (g x))
  rw [← cx_alt_real_pull_comp, ← cx_alt_real_pull_comp]
  have hlin : C.toLinearMap.comp A.toLinearMap = B.toLinearMap.comp L.toLinearMap := by
    ext v
    change C (A v) = B (L v)
    rw [hL]
    exact (DFunLike.congr_fun hB (C (A v))).symm
  rw [hlin]

theorem cx_actual_native_pullback_one_eval_in_charts (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxNativeAltField F N 1) (a x : M) (b : N)
    (ha : x ∈ (chartAt E a).source) (hb : g x ∈ (chartAt F b).source) (v : E) :
    cxActualNativeOneValue E
        (cxActualAtlasFormInChart E M a (cxNativeFieldPull E M F N g w) (chartAt E a x))
        (realLift E v) =
      cxActualNativeOneValue F (cxActualAtlasFormInChart F N b w (chartAt F b (g x)))
        (realLift F (fderiv ℝ (cxActualMapInCharts E M F N g a b) (chartAt E a x) v)) := by
  rw [cx_actual_native_pullback_in_charts E M F N g hg w a x b ha hb]
  rfl

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
variable {κ ι : Type*} [Fintype κ] [Fintype ι]

theorem cx_actual_native_bar_pullback_zero_eval (BE : Basis κ ℂ (Cx E)) (BF : Basis ι ℂ (Cx F))
    (g : M → N) (hg : ContMDiff IC JC ∞ g) (w : cxActualNativeSmoothBidegree F N 0 0)
    (a x : M) (b : N) (ha : x ∈ (chartAt E a).source) (hb : g x ∈ (chartAt F b).source) (v : E) :
    cxActualNativeOneValue E (cxActualAtlasFormInChart E M a
        (cxActualNativeDolbeaultDifferential E M 0 0 (cxActualNativePullbackZero E M F N g hg w)).val
          (chartAt E a x)) (realLift E v) =
      cxActualNativeOneValue E (cxActualAtlasFormInChart E M a
        (cxNativeFieldPull E M F N g (cxActualNativeDolbeaultDifferential F N 0 0 w).val)
          (chartAt E a x)) (realLift E v) := by
  let f := cxActualNativeZeroValue F N w.val
  have hf : cxActualNativeScalarChartSmooth F N f :=
    (cx_actual_native_zero_smooth_iff F N w.val).mp w.property.1
  have hE : chartAt E a x ∈ (chartAt E a).target := (chartAt E a).map_source ha
  have hF : chartAt F b (g x) ∈ (chartAt F b).target := (chartAt F b).map_source hb
  rw [cx_actual_native_bar_scalar_chart_eval E M BE a _ _ hE,
    cx_actual_native_pullback_one_eval_in_charts E M F N g hg _ a x b ha hb v,
    cx_actual_native_bar_scalar_chart_eval F N BF b w _ hF]
  rw [cx_actual_native_pullback_zero_value,
    cx_actual_native_scalar_pull_chart_fderiv E M F N g hg f hf a x b ha hb]
  simp only [ContinuousLinearMap.comp_apply]
  rw [cx_actual_holomorphic_map_chart_real_commutes_I E M F N g hg a b
    (cx_actual_map_in_charts_point E M F N g a x b ha hb)]

theorem cx_actual_native_bar_pullback_zero (g : M → N) (hg : ContMDiff IC JC ∞ g)
    (w : cxActualNativeSmoothBidegree F N 0 0) :
    (cxActualNativeDolbeaultDifferential E M 0 0
        (cxActualNativePullbackZero E M F N g hg w)).val =
      cxNativeFieldPull E M F N g (cxActualNativeDolbeaultDifferential F N 0 0 w).val := by
  let BE := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  let BF := (Basis.ofVectorSpace ℝ F).baseChange ℂ
  funext x
  let a := x
  let b := g x
  have ha := mem_chart_source E x
  have hb := mem_chart_source F (g x)
  apply cx_actual_native_alt_chart_coordinates_injective E M 1 a x ha
  suffices h : cxActualAtlasFormInChart E M a
      (cxActualNativeDolbeaultDifferential E M 0 0
        (cxActualNativePullbackZero E M F N g hg w)).val (chartAt E a x) =
      cxActualAtlasFormInChart E M a
        (cxNativeFieldPull E M F N g (cxActualNativeDolbeaultDifferential F N 0 0 w).val)
          (chartAt E a x) by
    unfold cxActualAtlasFormInChart at h
    rw [(chartAt E a).left_inv ha] at h
    exact h
  apply cx_actual_alt_ext_on_real_lifts (Basis.ofVectorSpace ℝ E)
  intro u
  have hu : u = fun _ => u 0 := by
    funext i
    rw [Subsingleton.elim (α := Fin 1) i (0 : Fin 1)]
  rw [hu]
  exact cx_actual_native_bar_pullback_zero_eval E M F N BE BF g hg w a x b ha hb (u 0)

theorem cx_actual_native_holomorphic_pullback_zero_preserves_cycles (g : M → N)
    (hg : ContMDiff IC JC ∞ g) (w : cxActualNativeDolbeaultCycles F N 0 0) :
    cxActualNativePullbackZero E M F N g hg w.val ∈ cxActualNativeDolbeaultCycles E M 0 0 := by
  change cxActualNativeDolbeaultDifferential E M 0 0
    (cxActualNativePullbackZero E M F N g hg w.val) = 0
  apply Subtype.ext
  rw [cx_actual_native_bar_pullback_zero E M F N g hg]
  have hw : cxActualNativeDolbeaultDifferential F N 0 0 w.val = 0 := w.property
  rw [hw]
  funext x
  change cxAltRealPull (mfderiv IR JR g x).toLinearMap 0 = 0
  exact map_zero _

end Chart

#print axioms cx_actual_native_pullback_in_charts
#print axioms cx_actual_native_pullback_one_eval_in_charts
#print axioms cx_actual_native_bar_pullback_zero_eval
#print axioms cx_actual_native_bar_pullback_zero
#print axioms cx_actual_native_holomorphic_pullback_zero_preserves_cycles

end CannasHarness.Chapter14ActualComplexification
