import CannasHarness.Chapter14ActualSignedHessianCancellation
import CannasHarness.Chapter14ActualSignedOverlapHessianResidual

/-!
# Actual overlap agreement of the chartwise signed exterior

The literal AX defect vanishes for the true symmetric Hessian of the
original transition. Agreement on real tangent lifts detects the full
complexified alternating form. No global section operation is built here.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1040000
noncomputable section

open Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℝ E]
variable {κ : Type*} [Fintype κ] {k : ℕ}
local notation "G" => cxActualAtlasOverlap E M

theorem cx_actual_signed_overlap_hessian_residual_zero (b₀ : Basis κ ℝ E)
    (a b : M) (w : cxNativeAltField E M k) (x : E) (hx : x ∈ (G a b).source)
    (v : Fin (k+1) → E) :
    cxActualSignedOverlapHessianResidual E M a b w x v = 0 := by
  let g := G a b
  let D := fderiv ℝ (g : E → E)
  let W := cxActualAtlasFormInChart E M b w
  change cxActualSignedHessianInsertionSum (W (g x)) (D x) (fderiv ℝ D x) v = 0
  exact cx_actual_signed_hessian_sum_zero_of_symmetric b₀ (W (g x)) (D x) (fderiv ℝ D x)
    (cx_actual_overlap_snd_fderiv_symmetric E M a b x hx) v

theorem cx_actual_signed_exterior_overlap_equality_on_real_lifts (b₀ : Basis κ ℝ E)
    (a b : M) (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    (x : E) (hx : x ∈ (G a b).source) (v : Fin (k+1) → E) :
    let g := G a b
    let D := fderiv ℝ (g : E → E)
    let B := b₀.baseChange ℂ
    cxActualChartSignedExterior E M B a w x (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) =
      cxActualChartSignedExterior E M B b w (g x) (fun i => (1 : ℂ) ⊗ₜ[ℝ] D x (v i)) := by
  have H := cx_actual_signed_overlap_exterior_residual_formula E M b₀ a b w hw x hx v
  simpa only [cx_actual_signed_overlap_hessian_residual_zero E M b₀ a b w x hx v,add_zero] using H

theorem cx_actual_signed_exterior_overlap_equality (b₀ : Basis κ ℝ E)
    (a b : M) (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    (x : E) (hx : x ∈ (G a b).source) :
    let g := G a b
    let D := fderiv ℝ (g : E → E) x
    let B := b₀.baseChange ℂ
    cxActualChartSignedExterior E M B a w x =
      cxAltRealPull D.toLinearMap (cxActualChartSignedExterior E M B b w (g x)) := by
  let g := G a b
  let D := fderiv ℝ (g : E → E) x
  let B := b₀.baseChange ℂ
  change cxActualChartSignedExterior E M B a w x =
    cxAltRealPull D.toLinearMap (cxActualChartSignedExterior E M B b w (g x))
  apply cx_actual_alt_ext_on_real_lifts b₀
  intro v
  exact (cx_actual_signed_exterior_overlap_equality_on_real_lifts E M b₀ a b w hw x hx v).trans
    (cx_alt_real_pull_tmul D.toLinearMap (cxActualChartSignedExterior E M B b w (g x))
      (fun _ => 1) v).symm

theorem cx_actual_signed_exterior_overlap_equality_arbitrary_bases {κ' : Type*} [Fintype κ']
    (B₁ : Basis κ ℂ (Cx E)) (B₂ : Basis κ' ℂ (Cx E))
    (a b : M) (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    (x : E) (hx : x ∈ (G a b).source) :
    let g := G a b
    let D := fderiv ℝ (g : E → E) x
    cxActualChartSignedExterior E M B₁ a w x =
      cxAltRealPull D.toLinearMap (cxActualChartSignedExterior E M B₂ b w (g x)) := by
  let g := G a b
  let b₀ := Basis.ofVectorSpace ℝ E
  let B := b₀.baseChange ℂ
  have ha : x ∈ (chartAt E a).target := hx.1
  have hb : g x ∈ (chartAt E b).target := (g.map_source hx).1
  change cxActualChartSignedExterior E M B₁ a w x =
    cxAltRealPull (fderiv ℝ (g : E → E) x).toLinearMap
      (cxActualChartSignedExterior E M B₂ b w (g x))
  rw [cx_actual_chart_signed_exterior_basis_independent E M B₁ B a w hw ha,
    cx_actual_chart_signed_exterior_basis_independent E M B₂ B b w hw hb]
  exact cx_actual_signed_exterior_overlap_equality E M b₀ a b w hw x hx

end

#print axioms cx_actual_signed_overlap_hessian_residual_zero
#print axioms cx_actual_signed_exterior_overlap_equality_on_real_lifts
#print axioms cx_actual_signed_exterior_overlap_equality
#print axioms cx_actual_signed_exterior_overlap_equality_arbitrary_bases

end CannasHarness.Chapter14ActualComplexification
