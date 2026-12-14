import CannasHarness.Chapter14ActualAltMovingTupleDerivative
import CannasHarness.Chapter14ActualComplexOverlapCoefficientTransport
import CannasHarness.Chapter14ActualChartCoefficientExterior

/-!
# Actual derivative of the moving overlap evaluation

The true pullback equation is used near a point in the open source of the
genuine complex transition. Differentiating the fixed table term gives
Dg in its base direction, and the moving argument terms are the true
second real derivatives of that transition in each inserted slot.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1170000
noncomputable section

open Module Filter Set ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators Topology
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M]
local notation "G" => cxActualAtlasOverlap E M

theorem cx_actual_overlap_nearby_real_lift_evaluation {k : ℕ}
    (a b : M) (w : cxNativeAltField E M k) (u : Fin k → E) (x : E)
    (hx : x ∈ (G a b).source) :
    (fun y => cxActualAtlasFormInChart E M a w y (fun i => (1 : ℂ) ⊗ₜ[ℝ] u i)) =ᶠ[𝓝 x]
    (fun y => cxActualAtlasFormInChart E M b w (G a b y)
      (fun i => (1 : ℂ) ⊗ₜ[ℝ] fderiv ℝ (G a b : E → E) y (u i))) := by
  filter_upwards [(G a b).open_source.mem_nhds hx] with y hy
  have h := cx_actual_overlap_native_form_equation E M a b w y hy
  rw [h]
  exact cx_alt_real_pull_tmul (fderiv ℝ (G a b : E → E) y).toLinearMap
    (cxActualAtlasFormInChart E M b w (G a b y)) (fun _ => 1) u

theorem cx_actual_overlap_moving_tangent_slot_hasFDerivAt (a b : M)
    (x : E) (hx : x ∈ (G a b).source) (u : E) :
    let D := fderiv ℝ (G a b : E → E)
    HasFDerivAt (fun y => D y u)
      ((ContinuousLinearMap.apply ℝ E u).comp (fderiv ℝ D x)) x := by
  let D := fderiv ℝ (G a b : E → E)
  have hD := ((cx_actual_overlap_real_fderiv_contDiffOn E M a b).contDiffAt
    ((G a b).open_source.mem_nhds hx)).differentiableAt (by simp)
  exact (ContinuousLinearMap.apply ℝ E u).hasFDerivAt.comp x hD.hasFDerivAt

variable [FiniteDimensional ℝ E]
variable {κ : Type*} [Fintype κ]

theorem cx_actual_overlap_moving_evaluation_real_derivative (b₀ : Basis κ ℝ E)
    {k : ℕ} (a b : M) (w : cxNativeAltField E M k)
    (hw : cxNativeAtlasCoeffRegular E M ∞ w)
    (x : E) (hx : x ∈ (G a b).source) (u : Fin k → E) (h : E) :
    let g := G a b
    let D := fderiv ℝ (g : E → E)
    let W := cxActualAtlasFormInChart E M b w
    let v : Fin k → E := fun i => D x (u i)
    fderiv ℝ (fun y => cxActualAtlasFormInChart E M a w y
      (fun i => (1 : ℂ) ⊗ₜ[ℝ] u i)) x h =
      fderiv ℝ (fun y => W y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v i)) (g x) (D x h) +
      ∑ i : Fin k, W (g x) (fun j => (1 : ℂ) ⊗ₜ[ℝ]
        Function.update v i (fderiv ℝ D x h (u i)) j) := by
  let g := G a b
  let D := fderiv ℝ (g : E → E)
  let W := cxActualAtlasFormInChart E M b w
  let v (y : E) (i : Fin k) := D y (u i)
  let A (i : Fin k) := (ContinuousLinearMap.apply ℝ E (u i)).comp (fderiv ℝ D x)
  have hg := ((cx_actual_overlap_real_contDiffOn E M a b).contDiffAt
    (g.open_source.mem_nhds hx)).differentiableAt (by simp)
  have ht : g x ∈ (chartAt E b).target := (g.map_source hx).1
  have hW := cx_actual_native_chart_table_differentiable E M (b₀.baseChange ℂ) b w hw ht
  have hC : DifferentiableAt ℝ
      (fun y => cxActualAltCoeff (b₀.baseChange ℂ) (W (g y))) x :=
    hW.comp x hg
  have hV (i : Fin k) : HasFDerivAt (fun y => v y i) (A i) x :=
    cx_actual_overlap_moving_tangent_slot_hasFDerivAt E M a b x hx (u i)
  have hm := cx_actual_alt_moving_real_tuple_fderiv b₀ (W ∘ g) v A x h hC hV
  have hFix := ((hw b (fun i => (1 : ℂ) ⊗ₜ[ℝ] v x i)).contDiffAt
    ((chartAt E b).open_target.mem_nhds ht)).differentiableAt (by simp)
  have hChain : fderiv ℝ (fun y => W (g y) (fun i => (1 : ℂ) ⊗ₜ[ℝ] v x i)) x =
      (fderiv ℝ (fun y => W y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v x i)) (g x)).comp (D x) :=
    fderiv_comp x hFix hg
  have heq := (cx_actual_overlap_nearby_real_lift_evaluation E M a b w u x hx).fderiv_eq (𝕜 := ℝ)
  change fderiv ℝ (fun y => cxActualAtlasFormInChart E M a w y
    (fun i => (1 : ℂ) ⊗ₜ[ℝ] u i)) x h =
    fderiv ℝ (fun y => W y (fun i => (1 : ℂ) ⊗ₜ[ℝ] v x i)) (g x) (D x h) +
      ∑ i : Fin k, W (g x) (fun j => (1 : ℂ) ⊗ₜ[ℝ]
        Function.update (v x) i (fderiv ℝ D x h (u i)) j)
  rw [heq]
  change fderiv ℝ (fun y => W (g y) (fun i => (1 : ℂ) ⊗ₜ[ℝ] v y i)) x h = _
  change fderiv ℝ (fun y => W (g y) (fun i => (1 : ℂ) ⊗ₜ[ℝ] v y i)) x h =
    fderiv ℝ (fun y => W (g y) (fun i => (1 : ℂ) ⊗ₜ[ℝ] v x i)) x h +
      ∑ i : Fin k, W (g x) (fun j => (1 : ℂ) ⊗ₜ[ℝ]
        Function.update (v x) i (A i h) j) at hm
  rw [hChain] at hm
  exact hm

end

#print axioms cx_actual_overlap_nearby_real_lift_evaluation
#print axioms cx_actual_overlap_moving_tangent_slot_hasFDerivAt
#print axioms cx_actual_overlap_moving_evaluation_real_derivative

end CannasHarness.Chapter14ActualComplexification
