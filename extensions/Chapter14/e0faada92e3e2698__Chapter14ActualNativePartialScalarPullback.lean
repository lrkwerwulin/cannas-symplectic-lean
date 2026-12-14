import CannasHarness.Chapter14ActualNativeBarScalarPullback

/-!
# The other scalar projection commutes with actual holomorphic pullback

The native (1,0) part is the remaining component of the true signed
scalar derivative after subtracting the actual (0,1) component.
Its agreement with the genuine manifold pullback uses the actual
cross-chart map, not an arbitrary model derivative.
-/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000
noncomputable section

open ChartedSpace Module
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.Chapter14ActualComplexification

section Scalar
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
variable {κ : Type*} [Fintype κ]

theorem cx_actual_native_partial_scalar_chart_eval (B : Basis κ ℂ (Cx E)) (a : M)
    (w : cxActualNativeSmoothBidegree E M 0 0) (y : E) (hy : y ∈ (chartAt E a).target) (v : E) :
    let D := fderiv ℝ (cxActualNativeScalarInChart E M a (cxActualNativeZeroValue E M w.val)) y
    cxActualNativeOneValue E (cxActualAtlasFormInChart E M a (cxActualNativePartial E M w).val y)
      (realLift E v) = (1/2 : ℂ) * (D v - Complex.I * D (Complex.I • v)) := by
  let D := fderiv ℝ (cxActualNativeScalarInChart E M a (cxActualNativeZeroValue E M w.val)) y
  let p := cxActualNativeBidegreePositive 0 0
  let C := cxActualChartExteriorTypeComponents E M B p a w y
  have ht := cx_actual_native_typed_exterior_pair_true_chart E M B a w y hy
  have hs := congrArg (fun t : ActualAlt (Fin 1) (Cx E) => t (fun _ => realLift E v))
    (cx_actual_chart_exterior_two_types_exact E M B p a w hy)
  change cxActualChartSignedExterior E M B a w.val y (fun _ => realLift E v) =
    (C.1.val + C.2.val) (fun _ => realLift E v) at hs
  rw [AlternatingMap.add_apply] at hs
  change cxActualNativeOneValue E (cxActualChartSignedExterior E M B a w.val y) (realLift E v) =
    cxActualNativeOneValue E C.1.val (realLift E v) +
      cxActualNativeOneValue E C.2.val (realLift E v) at hs
  have hb : cxActualAtlasFormInChart E M a (cxActualNativeDolbeaultDifferential E M 0 0 w).val y =
      C.1.val := ht.2
  have hp : cxActualAtlasFormInChart E M a (cxActualNativePartial E M w).val y = C.2.val := ht.1
  rw [← hb, ← hp, cx_actual_signed_zero_scalar_eval E M B a w y hy,
    cx_actual_native_bar_scalar_chart_eval E M B a w y hy] at hs
  let H : ℂ := (1/2 : ℂ) * (D v + Complex.I * D (Complex.I • v))
  let P : ℂ := cxActualNativeOneValue E
    (cxActualAtlasFormInChart E M a (cxActualNativePartial E M w).val y) (realLift E v)
  change D v = H + P at hs
  change P = (1/2 : ℂ) * (D v - Complex.I * D (Complex.I • v))
  calc
    P = H + P - H := by ring
    _ = D v - H := congrArg (fun z : ℂ => z - H) hs.symm
    _ = _ := by dsimp only [H]; ring

variable (F N : Type*) [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
    [IsScalarTower ℝ ℂ F] [FiniteDimensional ℝ F] [TopologicalSpace N] [ChartedSpace F N]
    [IsManifold 𝓘(ℂ,F) ∞ N]
variable {ι : Type*} [Fintype ι]

theorem cx_actual_native_partial_pullback_zero_eval (BE : Basis κ ℂ (Cx E)) (BF : Basis ι ℂ (Cx F))
    (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g)
    (w : cxActualNativeSmoothBidegree F N 0 0)
    (a x : M) (b : N) (ha : x ∈ (chartAt E a).source) (hb : g x ∈ (chartAt F b).source) (v : E) :
    cxActualNativeOneValue E (cxActualAtlasFormInChart E M a
      (cxActualNativePartial E M (cxActualNativePullbackZero E M F N g hg w)).val
        (chartAt E a x)) (realLift E v) =
    cxActualNativeOneValue E (cxActualAtlasFormInChart E M a
      (cxNativeFieldPull E M F N g (cxActualNativePartial F N w).val)
        (chartAt E a x)) (realLift E v) := by
  let f := cxActualNativeZeroValue F N w.val
  have hf : cxActualNativeScalarChartSmooth F N f :=
    (cx_actual_native_zero_smooth_iff F N w.val).mp w.property.1
  have hE : chartAt E a x ∈ (chartAt E a).target := (chartAt E a).map_source ha
  have hF : chartAt F b (g x) ∈ (chartAt F b).target := (chartAt F b).map_source hb
  rw [cx_actual_native_partial_scalar_chart_eval E M BE a _ _ hE,
    cx_actual_native_pullback_one_eval_in_charts E M F N g hg _ a x b ha hb v,
    cx_actual_native_partial_scalar_chart_eval F N BF b w _ hF,
    cx_actual_native_pullback_zero_value,
    cx_actual_native_scalar_pull_chart_fderiv E M F N g hg f hf a x b ha hb]
  simp only [ContinuousLinearMap.comp_apply]
  rw [cx_actual_holomorphic_map_chart_real_commutes_I E M F N g hg a b
    (cx_actual_map_in_charts_point E M F N g a x b ha hb)]

theorem cx_actual_native_partial_pullback_zero
    (g : M → N) (hg : ContMDiff 𝓘(ℂ,E) 𝓘(ℂ,F) ∞ g)
    (w : cxActualNativeSmoothBidegree F N 0 0) :
    (cxActualNativePartial E M (cxActualNativePullbackZero E M F N g hg w)).val =
      cxNativeFieldPull E M F N g (cxActualNativePartial F N w).val := by
  let BE := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  let BF := (Basis.ofVectorSpace ℝ F).baseChange ℂ
  funext x
  let a := x
  let b := g x
  have ha := mem_chart_source E x
  have hb := mem_chart_source F (g x)
  apply cx_actual_native_alt_chart_coordinates_injective E M 1 a x ha
  suffices h : cxActualAtlasFormInChart E M a
      (cxActualNativePartial E M (cxActualNativePullbackZero E M F N g hg w)).val (chartAt E a x) =
    cxActualAtlasFormInChart E M a
      (cxNativeFieldPull E M F N g (cxActualNativePartial F N w).val) (chartAt E a x) by
    unfold cxActualAtlasFormInChart at h
    rw [(chartAt E a).left_inv ha] at h
    exact h
  apply cx_actual_alt_ext_on_real_lifts (Basis.ofVectorSpace ℝ E)
  intro u
  have hu : u = fun _ => u 0 := by
    funext i
    rw [Subsingleton.elim (α := Fin 1) i (0 : Fin 1)]
  rw [hu]
  exact cx_actual_native_partial_pullback_zero_eval E M F N BE BF g hg w a x b ha hb (u 0)

end Scalar

#print axioms cx_actual_native_partial_scalar_chart_eval
#print axioms cx_actual_native_partial_pullback_zero_eval
#print axioms cx_actual_native_partial_pullback_zero

end CannasHarness.Chapter14ActualComplexification
