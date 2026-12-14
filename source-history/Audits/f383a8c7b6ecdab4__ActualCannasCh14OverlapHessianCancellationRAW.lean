import CannasHarness.Chapter14ActualLocalSignedExteriorOverlapEquality

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1150000

open Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace ActualCannasCh14OverlapHessianCancellationRAW
open CannasHarness.Chapter14ActualComplexification

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {κ κ' : Type*} [Fintype κ] [Fintype κ'] {k : ℕ}

theorem original_true_continuous_real_lift_restriction_values
    (B : Basis κ ℝ E) (w : (ℂ ⊗[ℝ] E) [⋀^Fin k]→ₗ[ℂ] ℂ) :
    ∃ f : E [⋀^Fin k]→L[ℝ] ℂ,
      ∀ v : Fin k → E, f v = w (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) :=
  ⟨cxActualAltRealLiftContinuous B w, cx_actual_alt_real_lift_continuous_apply B w⟩

variable {M : Type*} [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E]
    [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ,E) ∞ M]

omit [NormedSpace ℂ E] [IsScalarTower ℝ ℂ E] [IsManifold 𝓘(ℂ,E) ∞ M] in
theorem original_exact_AX_hessian_residual_is_the_actual_real_lift_alternation
    (B : Basis κ ℝ E) (a b : M) (w : cxNativeAltField E M k) (x : E)
    (v : Fin (k+1) → E) :
    let g : OpenPartialHomeomorph E E := (chartAt E a).symm.trans (chartAt E b)
    let D := fderiv ℝ (g : E → E)
    let H := fderiv ℝ D x
    let W := cxActualAtlasFormInChart E M b w (g x)
    cxActualSignedOverlapHessianResidual E M a b w x v =
      ContinuousAlternatingMap.alternatizeUncurryFin
        (((cxActualAltRealLiftContinuous B W).fderivCompContinuousLinearMap (D x)).comp H) v :=
  cx_actual_signed_hessian_sum_is_literal_continuous_alternation B _ _ _ _

theorem original_literal_signed_Hessian_residual_cancelled
    (B : Basis κ ℝ E) (a b : M) (w : cxNativeAltField E M k) (x : E)
    (hx : x ∈ ((chartAt E a).symm.trans (chartAt E b)).source) (v : Fin (k+1) → E) :
    let g : OpenPartialHomeomorph E E := (chartAt E a).symm.trans (chartAt E b)
    let D := fderiv ℝ (g : E → E)
    (∑ i : Fin (k+1), (-1 : ℂ)^i.val * ∑ j : Fin k,
      cxActualAtlasFormInChart E M b w (g x) (fun l => (1 : ℂ) ⊗ₜ[ℝ]
        Function.update (fun t => D x (v (i.succAbove t))) j
          (fderiv ℝ D x (v i) (v (i.succAbove j))) l)) = 0 :=
  cx_actual_signed_overlap_hessian_residual_zero E M B a b w x hx v

theorem original_both_actual_charts_have_same_full_complexified_signed_exterior_pullback
    (B₁ : Basis κ ℂ (ℂ ⊗[ℝ] E)) (B₂ : Basis κ' ℂ (ℂ ⊗[ℝ] E))
    (a b : M) (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    (x : E) (hx : x ∈ ((chartAt E a).symm.trans (chartAt E b)).source) :
    let g : OpenPartialHomeomorph E E := (chartAt E a).symm.trans (chartAt E b)
    let D := fderiv ℝ (g : E → E) x
    cxActualChartSignedExterior E M B₁ a w x =
      (cxActualChartSignedExterior E M B₂ b w (g x)).compLinearMap (D.toLinearMap.baseChange ℂ) :=
  cx_actual_signed_exterior_overlap_equality_arbitrary_bases E M B₁ B₂ a b w hw x hx

#print axioms original_true_continuous_real_lift_restriction_values
#print axioms original_exact_AX_hessian_residual_is_the_actual_real_lift_alternation
#print axioms original_literal_signed_Hessian_residual_cancelled
#print axioms original_both_actual_charts_have_same_full_complexified_signed_exterior_pullback

end ActualCannasCh14OverlapHessianCancellationRAW
