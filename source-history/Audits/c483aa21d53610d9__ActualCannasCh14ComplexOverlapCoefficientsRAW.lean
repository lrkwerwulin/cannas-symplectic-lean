import CannasHarness.Chapter14ActualComplexOverlapRegularity

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1180000

open Set Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace ActualCannasCh14ComplexOverlapCoefficientsRAW
open CannasHarness.Chapter14ActualComplexification

variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
    [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℝ E]
variable {κ : Type*} [Fintype κ]

theorem original_actual_real_overlap_derivative_tensor_entries_smooth
    (v : Basis κ ℝ E) (a b : M) :
    let g : OpenPartialHomeomorph E E := (chartAt E a).symm.trans (chartAt E b)
    ContDiffOn ℝ ∞ (fun y (i j : κ) =>
      (v.baseChange ℂ).coord i ((fderiv ℝ (g : E → E) y).toLinearMap.baseChange ℂ
        (v.baseChange ℂ j))) g.source := by
  dsimp only
  apply contDiffOn_pi.mpr
  intro i
  apply contDiffOn_pi.mpr
  intro j
  have h := cx_base_change_matrix_entry_smooth v _
    (cx_actual_overlap_real_fderiv_contDiffOn E M a b) i j
  exact h.congr (fun y _ => cx_base_change_matrix_entry_actual v _ i j)

omit [FiniteDimensional ℝ E] in
theorem original_same_native_form_actual_overlap_matrix_formula
    (v : Basis κ ℝ E) {k : ℕ} (a b : M) (w : cxNativeAltField E M k)
    (u : Fin k → κ) (y : E)
    (hy : y ∈ ((chartAt E a).symm.trans (chartAt E b)).source) :
    let g : OpenPartialHomeomorph E E := (chartAt E a).symm.trans (chartAt E b)
    let D := fderiv ℝ (g : E → E) y
    cxActualAtlasFormInChart E M a w y (fun i => v.baseChange ℂ (u i)) =
      ∑ t : Fin k → κ,
        cxActualAtlasFormInChart E M b w (g y) (fun i => v.baseChange ℂ (t i)) *
          ∏ i, (v.coord (t i) (D (v (u i))) : ℂ) :=
  cx_actual_overlap_native_coefficients_equation E M v a b w y hy u

theorem original_actual_smooth_native_coefficients_local_overlap_iff
    {k : ℕ} (a b : M) (w : cxNativeAltField E M k) (s : Set E)
    (hs : s ⊆ ((chartAt E a).symm.trans (chartAt E b)).source) :
    (∀ u : Fin k → ℂ ⊗[ℝ] E, ContDiffOn ℝ ∞ (fun y => cxActualAtlasFormInChart E M a w y u) s) ↔
    (∀ u : Fin k → ℂ ⊗[ℝ] E, ContDiffOn ℝ ∞ (fun y => cxActualAtlasFormInChart E M b w y u)
      (((chartAt E a).symm.trans (chartAt E b) : OpenPartialHomeomorph E E) '' s)) :=
  cx_actual_overlap_native_fixed_argument_smooth_iff E M a b w hs

theorem original_actual_typed_projection_local_overlap_smooth
    {k : ℕ} (p : Fin (k+1)) (a b : M) (w : cxNativeAltField E M k) (s : Set E)
    (hs : s ⊆ ((chartAt E a).symm.trans (chartAt E b)).source)
    (h : ∀ u : Fin k → ℂ ⊗[ℝ] E,
      ContDiffOn ℝ ∞ (fun y => cxActualAtlasFormInChart E M a w y u) s) :
    ∀ u : Fin k → ℂ ⊗[ℝ] E, ContDiffOn ℝ ∞
      (fun y => cxActualAtlasFormInChart E M b (cxActualAtlasFieldProjection E M p w) y u)
      (((chartAt E a).symm.trans (chartAt E b) : OpenPartialHomeomorph E E) '' s) :=
  cx_actual_overlap_projected_fixed_argument_smooth E M p a b w hs h

#print axioms original_actual_real_overlap_derivative_tensor_entries_smooth
#print axioms original_same_native_form_actual_overlap_matrix_formula
#print axioms original_actual_smooth_native_coefficients_local_overlap_iff
#print axioms original_actual_typed_projection_local_overlap_smooth

end ActualCannasCh14ComplexOverlapCoefficientsRAW
