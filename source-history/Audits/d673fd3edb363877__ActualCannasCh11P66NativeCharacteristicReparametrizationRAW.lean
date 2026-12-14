import CannasHarness.Chapter11ActualS3NativeCharacteristicReparametrization

/-! Literal tests for the original same-α embeddings, including eligibility
for a true orientation-reversing coordinate change and the unchanged
actual determinant sign, not an integer index. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ActualCannasCh11P66ReparamAudit
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Function Set
open scoped Topology ContDiff Manifold
local notation "P" => (Fin 2 → ℝ)
local notation "I₂" => 𝓘(ℝ, ActualSurfaceCoord)
local notation "I₃" => 𝓘(ℝ, X)

local instance ch11ReparamRaw_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11ReparamRaw_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem true_same_native_tangent_vector_at_same_embedded_point
    (α : NativeCotangentField) {ι : P → S3} {φ : P → P} {x : P}
    (hι : MDifferentiableAt I₂ I₃ ι (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : ι (φ x) ∈ (actualStereo s hs).source)
    (hNew : (ι ∘ φ) x ∈ (actualStereo t ht).source) :
    mfderiv I₂ I₃ (ι ∘ φ) x (actualS3CharacteristicSurfaceGenerator α (ι ∘ φ) t ht x) =
      (fderiv ℝ φ x).det •
      mfderiv I₂ I₃ ι (φ x) (actualS3CharacteristicSurfaceGenerator α ι s hs (φ x)) :=
  actual_s3_characteristic_true_tangent_generator_rescales_by_signed_det α hι hφ s t hs ht hOld hNew

theorem true_same_generator_det_and_nonzero_trace_under_either_orientation
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : P → S3} {φ : P → P} {U V : Set P}
    (hU : IsOpen U) (hV : IsOpen V) (hι : ContMDiffOn I₂ I₃ ∞ ι U)
    (hφ : ContDiffOn ℝ ∞ φ V) (hMap : MapsTo φ V U)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : MapsTo ι U (actualStereo s hs).source)
    (hNew : MapsTo (ι ∘ φ) V (actualStereo t ht).source)
    {x : P} (hx : x ∈ V) (hA : (fderiv ℝ φ x).det ≠ 0)
    (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs (φ x) = 0) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    let Wφ := actualS3CharacteristicSurfaceGenerator α (ι ∘ φ) t ht
    let D := fderiv ℝ W (φ x)
    let D' := fderiv ℝ Wφ x
    Wφ x = 0 ∧ (D'.det ≠ 0 ↔ D.det ≠ 0) ∧
      (0 < D'.det ↔ 0 < D.det) ∧ (D'.det < 0 ↔ D.det < 0) ∧
      (actualSurfaceCharacteristicDivergence Wφ x ≠ 0 ↔
        actualSurfaceCharacteristicDivergence W (φ x) ≠ 0) := by
  obtain ⟨h,h0,hp,hn,ht0⟩ := actual_s3_characteristic_zero_reparametrization_preserves_both_det_signs
    α hα hU hV hι hφ hMap s t hs ht hOld hNew hx hA hZero
  exact ⟨h,not_congr h0,hp,hn,not_congr ht0⟩

theorem true_orientation_reversal_flips_actual_trace_not_actual_det_sign
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : P → S3} {φ : P → P} {U V : Set P}
    (hU : IsOpen U) (hV : IsOpen V) (hι : ContMDiffOn I₂ I₃ ∞ ι U)
    (hφ : ContDiffOn ℝ ∞ φ V) (hMap : MapsTo φ V U)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : MapsTo ι U (actualStereo s hs).source)
    (hNew : MapsTo (ι ∘ φ) V (actualStereo t ht).source)
    {x : P} (hx : x ∈ V) (hA : (fderiv ℝ φ x).det < 0)
    (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs (φ x) = 0) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    let Wφ := actualS3CharacteristicSurfaceGenerator α (ι ∘ φ) t ht
    (0 < (fderiv ℝ Wφ x).det ↔ 0 < (fderiv ℝ W (φ x)).det) ∧
      (0 < actualSurfaceCharacteristicDivergence Wφ x ↔
        actualSurfaceCharacteristicDivergence W (φ x) < 0) := by
  let W := actualS3CharacteristicSurfaceGenerator α ι s hs
  let Wφ := actualS3CharacteristicSurfaceGenerator α (ι ∘ φ) t ht
  obtain ⟨_,_,hp,_,_⟩ := actual_s3_characteristic_zero_reparametrization_preserves_both_det_signs
    α hα hU hV hι hφ hMap s t hs ht hOld hNew hx hA.ne hZero
  obtain ⟨_,_,hTr⟩ := actual_s3_characteristic_zero_reparametrized_jet_det_and_trace
    α hα hU hV hι hφ hMap s t hs ht hOld hNew hx hZero
  refine ⟨hp,?_⟩
  change 0 < actualSurfaceCharacteristicDivergence Wφ x ↔
    actualSurfaceCharacteristicDivergence W (φ x) < 0
  rw [hTr]
  constructor
  · intro hh
    by_contra h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hA.le (le_of_not_gt h))) hh
  · exact mul_pos_of_neg_of_neg hA

theorem actual_local_inverse_window_is_not_a_formal_change_of_basis
    {φ : P → P} {V U : Set P} (hV : IsOpen V) (hφ : ContDiffOn ℝ ∞ φ V)
    (hMap : MapsTo φ V U) {x : P} (hx : x ∈ V) (hA : (fderiv ℝ φ x).det ≠ 0) :
    ∃ q : OpenPartialHomeomorph P P,
      x ∈ q.source ∧ q.source ⊆ V ∧ q.target ⊆ U ∧
      (q : P → P) = φ ∧ ContDiffOn ℝ ∞ (q : P → P) q.source ∧
      ContDiffOn ℝ ∞ (q.symm : P → P) q.target ∧
      (∀ y ∈ q.source, (fderiv ℝ φ y).det ≠ 0) :=
  actual_surface_true_smooth_local_inverse_of_real_reparametrization hV hφ hMap hx hA

#print axioms true_same_native_tangent_vector_at_same_embedded_point
#print axioms true_same_generator_det_and_nonzero_trace_under_either_orientation
#print axioms true_orientation_reversal_flips_actual_trace_not_actual_det_sign
#print axioms actual_local_inverse_window_is_not_a_formal_change_of_basis
end ActualCannasCh11P66ReparamAudit
