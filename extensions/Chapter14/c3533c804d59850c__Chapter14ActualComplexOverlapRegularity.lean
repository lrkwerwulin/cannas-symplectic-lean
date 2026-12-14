import CannasHarness.Chapter14ActualComplexOverlapCoefficientTransport

/-!
# Genuine overlap-local independence of the native coefficient predicate

Smoothness of the true native form in one chart transports to the other on
the exact corresponding subsets. The inverse chart transition is the actual
reverse transition, so this is an iff, also with unrelated finite coefficient
bases. The same consequence applies to the exact intrinsic projector.
-/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1020000
noncomputable section

open Set Module ChartedSpace
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.Chapter14ActualComplexification

section
variable (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [IsScalarTower ℝ ℂ E] [TopologicalSpace M] [ChartedSpace E M]
local notation "G" => cxActualAtlasOverlap E M

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem cx_actual_overlap_reverse_image (a b : M) {s : Set E} (hs : s ⊆ (G a b).source) :
    (G b a : E → E) '' ((G a b : E → E) '' s) = s := by
  rw [← cx_actual_overlap_symm E M a b, Set.image_image]
  ext y
  constructor
  · rintro ⟨x,hx,rfl⟩
    change (G a b).symm (G a b x) ∈ s
    rwa [(G a b).left_inv (hs hx)]
  · intro hy
    exact ⟨y, hy, (G a b).left_inv (hs hy)⟩

omit [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E] in
theorem cx_actual_overlap_image_in_reverse_source (a b : M) {s : Set E}
    (hs : s ⊆ (G a b).source) :
    (G a b : E → E) '' s ⊆ (G b a).source := by
  rw [← cx_actual_overlap_symm E M a b]
  rintro _ ⟨x,hx,rfl⟩
  exact (G a b).map_source (hs hx)

variable [IsManifold 𝓘(ℂ,E) ∞ M] [FiniteDimensional ℝ E]

theorem cx_actual_overlap_native_coefficients_iff {κ : Type*} [Fintype κ]
    (v : Basis κ ℝ E) {k : ℕ} (a b : M) (w : cxNativeAltField E M k) {s : Set E}
    (hs : s ⊆ (G a b).source) :
    ContDiffOn ℝ ∞
      (fun y => cxActualAltCoeff (v.baseChange ℂ) (cxActualAtlasFormInChart E M a w y)) s ↔
    ContDiffOn ℝ ∞
      (fun y => cxActualAltCoeff (v.baseChange ℂ) (cxActualAtlasFormInChart E M b w y))
      ((G a b : E → E) '' s) := by
  constructor
  · intro h
    apply cx_actual_overlap_native_coefficients_transport E M v b a w
      (cx_actual_overlap_image_in_reverse_source E M a b hs)
    rwa [cx_actual_overlap_reverse_image E M a b hs]
  · exact cx_actual_overlap_native_coefficients_transport E M v a b w hs

theorem cx_actual_overlap_native_arbitrary_basis_coefficients_iff
    {κ κ' : Type*} [Fintype κ] [Fintype κ']
    (v : Basis κ ℂ (Cx E)) (v' : Basis κ' ℂ (Cx E))
    {k : ℕ} (a b : M) (w : cxNativeAltField E M k) {s : Set E} (hs : s ⊆ (G a b).source) :
    ContDiffOn ℝ ∞
      (fun y => cxActualAltCoeff v (cxActualAtlasFormInChart E M a w y)) s ↔
    ContDiffOn ℝ ∞
      (fun y => cxActualAltCoeff v' (cxActualAtlasFormInChart E M b w y)) ((G a b : E → E) '' s) := by
  let B := Basis.ofVectorSpace ℝ E
  exact (cx_actual_alt_basis_change_coefficient_smooth v (B.baseChange ℂ) _).trans
    ((cx_actual_overlap_native_coefficients_iff E M B a b w hs).trans
      (cx_actual_alt_basis_change_coefficient_smooth (B.baseChange ℂ) v' _))

theorem cx_actual_overlap_native_fixed_argument_smooth_iff {k : ℕ}
    (a b : M) (w : cxNativeAltField E M k) {s : Set E} (hs : s ⊆ (G a b).source) :
    (∀ z : Fin k → Cx E, ContDiffOn ℝ ∞ (fun y => cxActualAtlasFormInChart E M a w y z) s) ↔
    (∀ z : Fin k → Cx E,
      ContDiffOn ℝ ∞ (fun y => cxActualAtlasFormInChart E M b w y z) ((G a b : E → E) '' s)) := by
  let B := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  exact (cx_actual_alt_coeff_smooth_equiv B _).symm.trans
    ((cx_actual_overlap_native_arbitrary_basis_coefficients_iff E M B B a b w hs).trans
      (cx_actual_alt_coeff_smooth_equiv B _))

theorem cx_actual_overlap_projected_fixed_argument_smooth {k : ℕ}
    (p : Fin (k+1)) (a b : M) (w : cxNativeAltField E M k) {s : Set E}
    (hs : s ⊆ (G a b).source)
    (h : ∀ z : Fin k → Cx E,
      ContDiffOn ℝ ∞ (fun y => cxActualAtlasFormInChart E M a w y z) s) :
    ∀ z : Fin k → Cx E, ContDiffOn ℝ ∞
      (fun y => cxActualAtlasFormInChart E M b (cxActualAtlasFieldProjection E M p w) y z)
      ((G a b : E → E) '' s) := by
  apply (cx_actual_overlap_native_fixed_argument_smooth_iff E M a b _ hs).mp
  let B := (Basis.ofVectorSpace ℝ E).baseChange ℂ
  let P := cxNativeTypeProjection E (cxAtlasModelJ E) (cx_atlas_model_J_square E) p
  intro z
  have hp := cx_actual_alt_constant_operator_smooth_eval B P (cxActualAtlasFormInChart E M a w)
    (fun u => h (fun i => B (u i))) z
  exact hp.congr (fun y hy => DFunLike.congr_fun
    (cx_intrinsic_projected_coeff_on_real_chart_target E M p a w y (hs hy).1) z)

end

#print axioms cx_actual_overlap_reverse_image
#print axioms cx_actual_overlap_image_in_reverse_source
#print axioms cx_actual_overlap_native_coefficients_iff
#print axioms cx_actual_overlap_native_arbitrary_basis_coefficients_iff
#print axioms cx_actual_overlap_native_fixed_argument_smooth_iff
#print axioms cx_actual_overlap_projected_fixed_argument_smooth

end CannasHarness.Chapter14ActualComplexification
