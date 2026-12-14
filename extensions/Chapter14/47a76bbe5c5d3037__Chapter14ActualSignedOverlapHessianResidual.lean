import CannasHarness.Chapter14ActualMovingOverlapDerivative
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The exact signed Hessian residual in the true overlap

The actual signed exterior from the first chart equals the scalar-extended
pullback of the other signed exterior, plus the literal signed Hessian
insertion terms (here evaluated on actual real lifts). The real Hessian
is symmetric. This module does not assert cancellation of the residual.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000
noncomputable section

open Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "G" => cxActualAtlasOverlap E M

theorem cx_actual_overlap_snd_fderiv_symmetric (a b : M)
    (x : E) (hx : x ∈ (G a b).source) (u v : E) :
    let g := (G a b : E → E)
    fderiv ℝ (fderiv ℝ g) x u v = fderiv ℝ (fderiv ℝ g) x v u := by
  have hg := (cx_actual_overlap_real_contDiffOn E M a b).contDiffAt
    ((G a b).open_source.mem_nhds hx)
  have hg₂ := contDiffAt_infty.1 hg 2
  exact (hg₂.isSymmSndFDerivAt (by simp)).eq u v

def cxActualSignedOverlapHessianResidual {k : ℕ} (a b : M) (w : cxNativeAltField E M k)
    (x : E) (v : Fin (k+1) → E) : ℂ :=
  let g := G a b
  let D := fderiv ℝ (g : E → E)
  let W := cxActualAtlasFormInChart E M b w
  ∑ i : Fin (k+1), (-1 : ℂ)^i.val *
    ∑ j : Fin k, W (g x) (fun l => (1 : ℂ) ⊗ₜ[ℝ]
      Function.update (fun t => D x (v (i.succAbove t))) j
        (fderiv ℝ D x (v i) (v (i.succAbove j))) l)

variable [FiniteDimensional ℝ E]
variable {κ : Type*} [Fintype κ] {k : ℕ}

theorem cx_actual_signed_overlap_exterior_residual_formula (b₀ : Basis κ ℝ E)
    (a b : M) (w : cxNativeAltField E M k) (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    (x : E) (hx : x ∈ (G a b).source) (v : Fin (k+1) → E) :
    let g := G a b
    let D := fderiv ℝ (g : E → E)
    let B := b₀.baseChange ℂ
    cxActualChartSignedExterior E M B a w x (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) =
      cxActualChartSignedExterior E M B b w (g x) (fun i => (1 : ℂ) ⊗ₜ[ℝ] D x (v i)) +
      cxActualSignedOverlapHessianResidual E M a b w x v := by
  let g := G a b
  let B := b₀.baseChange ℂ
  let D := fderiv ℝ (g : E → E)
  let W := cxActualAtlasFormInChart E M b w
  let A := cxActualAtlasFormInChart E M a w
  have ha : x ∈ (chartAt E a).target := hx.1
  have hb : g x ∈ (chartAt E b).target := (g.map_source hx).1
  let U (i : Fin (k+1)) : Fin k → E := fun j => D x (v (i.succAbove j))
  let X (i : Fin (k+1)) := fderiv ℝ (fun y => W y (fun j => (1 : ℂ) ⊗ₜ[ℝ] U i j))
    (g x) (D x (v i))
  let H (i : Fin (k+1)) := ∑ j : Fin k, W (g x) (fun l => (1 : ℂ) ⊗ₜ[ℝ]
    Function.update (U i) j (fderiv ℝ D x (v i) (v (i.succAbove j))) l)
  let Y (i : Fin (k+1)) := fderiv ℝ (fun y => A y (fun j => (1 : ℂ) ⊗ₜ[ℝ] v (i.succAbove j))) x (v i)
  have h (i : Fin (k+1)) : Y i = X i + H i :=
    cx_actual_overlap_moving_evaluation_real_derivative E M b₀ a b w hw x hx
      (fun j => v (i.succAbove j)) (v i)
  change cxActualChartSignedExterior E M B a w x (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i) =
    cxActualChartSignedExterior E M B b w (g x) (fun i => (1 : ℂ) ⊗ₜ[ℝ] D x (v i)) +
      cxActualSignedOverlapHessianResidual E M a b w x v
  rw [cx_actual_chart_signed_exterior_real_lift_formula E M B a w hw ha v,
    cx_actual_chart_signed_exterior_real_lift_formula E M B b w hw hb (fun i => D x (v i))]
  change (∑ i : Fin (k+1), (-1 : ℂ)^i.val * Y i) =
    (∑ i : Fin (k+1), (-1 : ℂ)^i.val * X i) + ∑ i : Fin (k+1), (-1 : ℂ)^i.val * H i
  simp only [h, mul_add, Finset.sum_add_distrib]

end

#print axioms cx_actual_overlap_snd_fderiv_symmetric
#print axioms cxActualSignedOverlapHessianResidual
#print axioms cx_actual_signed_overlap_exterior_residual_formula

end CannasHarness.Chapter14ActualComplexification
