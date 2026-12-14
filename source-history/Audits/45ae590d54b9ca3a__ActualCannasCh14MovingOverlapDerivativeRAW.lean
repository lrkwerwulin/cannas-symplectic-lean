import CannasHarness.Chapter14ActualSignedOverlapHessianResidual

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1250000

open Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace ActualCannasCh14MovingOverlapDerivativeRAW
open CannasHarness.Chapter14ActualComplexification

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℝ E]
variable {κ : Type*} [Fintype κ] {k : ℕ}

theorem original_true_chart_genuine_moving_real_tuple_chain_rule
    (B : Basis κ ℝ E) (a b : M) (w : cxNativeAltField E M k)
    (hw : cxNativeAtlasCoeffRegular E M ∞ w) (x : E)
    (hx : x ∈ ((chartAt E a).symm.trans (chartAt E b)).source)
    (u : Fin k → E) (h : E) :
    let g : OpenPartialHomeomorph E E := (chartAt E a).symm.trans (chartAt E b)
    let D := fderiv ℝ (g : E → E)
    let W := cxActualAtlasFormInChart E M b w
    let v : Fin k → E := fun i => D x (u i)
    fderiv ℝ (fun y => cxActualAtlasFormInChart E M a w y
      (fun i => (1 : ℂ) ⊗ₜ[ℝ] u i)) x h =
      fderiv ℝ (fun z => W z (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i)) (g x) (D x h) +
      ∑ i : Fin k, W (g x) (fun j => (1 : ℂ) ⊗ₜ[ℝ]
        Function.update v i (fderiv ℝ D x h (u i)) j) :=
  cx_actual_overlap_moving_evaluation_real_derivative E M B a b w hw x hx u h

omit [FiniteDimensional ℝ E] in
theorem original_actual_overlap_second_fderiv_is_symmetric (a b : M) (x : E)
    (hx : x ∈ ((chartAt E a).symm.trans (chartAt E b)).source) (u v : E) :
    let g := (((chartAt E a).symm.trans (chartAt E b) : OpenPartialHomeomorph E E) : E → E)
    fderiv ℝ (fderiv ℝ g) x u v = fderiv ℝ (fderiv ℝ g) x v u :=
  cx_actual_overlap_snd_fderiv_symmetric E M a b x hx u v

theorem original_actual_signed_exterior_overlap_difference_is_the_literal_hessian_sum
    (B : Basis κ ℝ E) (a b : M) (w : cxNativeAltField E M k)
    (hw : cxNativeAtlasCoeffRegular E M ∞ w) (x : E)
    (hx : x ∈ ((chartAt E a).symm.trans (chartAt E b)).source) (v : Fin (k+1) → E) :
    let g : OpenPartialHomeomorph E E := (chartAt E a).symm.trans (chartAt E b)
    let D := fderiv ℝ (g : E → E)
    cxActualChartSignedExterior E M (B.baseChange ℂ) a w x (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) =
      cxActualChartSignedExterior E M (B.baseChange ℂ) b w (g x) (fun i => (1 : ℂ) ⊗ₜ[ℝ] D x (v i)) +
      ∑ i : Fin (k+1), (-1 : ℂ)^i.val * ∑ j : Fin k,
        cxActualAtlasFormInChart E M b w (g x) (fun l => (1 : ℂ) ⊗ₜ[ℝ]
          Function.update (fun t => D x (v (i.succAbove t))) j
            (fderiv ℝ D x (v i) (v (i.succAbove j))) l) :=
  cx_actual_signed_overlap_exterior_residual_formula E M B a b w hw x hx v

#print axioms original_true_chart_genuine_moving_real_tuple_chain_rule
#print axioms original_actual_overlap_second_fderiv_is_symmetric
#print axioms original_actual_signed_exterior_overlap_difference_is_the_literal_hessian_sum

end ActualCannasCh14MovingOverlapDerivativeRAW
