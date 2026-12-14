import CannasHarness.Chapter11ActualS3NativeCharacteristicGaugeJet

/-! Literal native underlying kernels and the actual same surface and
first jets, with no globally chosen preferred chart or unit field. -/
set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ActualCannasCh11ContactGaugeAudit
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Function Set
open scoped Topology ContDiff Manifold
local notation "P" => (Fin 2 → ℝ)
local notation "I₃" => 𝓘(ℝ, X)
local notation "I₂" => 𝓘(ℝ, P)
local notation "I₁" => 𝓘(ℝ, ℝ)

local instance ch11ContactGaugeRaw_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11ContactGaugeRaw_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem actual_equal_native_kernel_has_unique_genuine_smooth_nonzero_scalar
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hβ : ActualS3NativeCovectorSmoothInTrueCharts β)
    (hK : ∀ p, (α p).toLinearMap.ker = (β p).toLinearMap.ker) :
    ∃! g : S3 → ℝ, ContMDiff I₃ I₁ ∞ g ∧ (∀ p, g p ≠ 0) ∧
      (∀ (p : S3) (v : ActualS3Tangent p), β p v = g p * α p v) := by
  obtain ⟨g,⟨hS,hN,hF⟩,hg⟩ := actual_s3_native_contact_plane_has_unique_smooth_nonzero_gauge
    α β hnα hα hβ hK
  refine ⟨g,⟨hS,hN,?_⟩,?_⟩
  · intro p v
    exact congrArg (fun T : NativeCotangentFiber p => T v) (hF p)
  · intro f hf
    apply hg f
    exact ⟨hf.1,hf.2.1,fun p => ContinuousLinearMap.ext (hf.2.2 p)⟩

theorem actual_same_plane_same_surface_real_zero_and_signed_first_derivative
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hK : ∀ p, (α p).toLinearMap.ker = (β p).toLinearMap.ker)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hβ : ActualS3NativeCovectorSmoothInTrueCharts β)
    {ι : P → S3} {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn I₂ I₃ ∞ ι U)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : MapsTo ι U (actualStereo s hs).source) (hNew : MapsTo ι U (actualStereo t ht).source)
    {x : P} (hx : x ∈ U) (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0) :
    let A := actualS3CharacteristicSurfaceGenerator α ι s hs
    let B := actualS3CharacteristicSurfaceGenerator β ι t ht
    ∃ g : S3 → ℝ, ContMDiff I₃ I₁ ∞ g ∧ (∀ p, g p ≠ 0) ∧
      (∀ p, β p = g p • α p) ∧ (∀ y ∈ U, B y = g (ι y) • A y) ∧ B x = 0 ∧
      fderiv ℝ B x = g (ι x) • fderiv ℝ A x ∧
      (fderiv ℝ B x).det = (g (ι x))^2 * (fderiv ℝ A x).det := by
  let g := actualS3NativeSamePlaneGauge α β hnα hK
  let A := actualS3CharacteristicSurfaceGenerator α ι s hs
  let B := actualS3CharacteristicSurfaceGenerator β ι t ht
  have hS (y : P) (hy : y ∈ U) : B y = g (ι y) • A y :=
    actual_s3_characteristic_surface_same_contact_plane_generator_scales α β hnα hK
      ((hι.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)) s t hs ht (hOld hy) (hNew hy)
  obtain ⟨hF,hD,_⟩ := actual_s3_characteristic_surface_gauge_true_zero_jet_det_and_trace
    α β hnα hK hα hβ hU hι s t hs ht hOld hNew hx hZero
  refine ⟨g,actual_s3_native_same_plane_gauge_is_true_global_manifold_smooth α β hnα hα hβ hK,
    actual_s3_native_same_plane_gauge_nonzero_everywhere α β hnα hK,
    actual_s3_native_same_plane_gauge_recovers_true_covector α β hnα hK,hS,?_,hF,hD⟩
  change B x = 0
  rw [hS x hx,show A x = 0 from hZero,smul_zero]

theorem actual_same_native_contact_plane_signs_independent_of_choice_of_defining_form
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hK : ∀ p, (α p).toLinearMap.ker = (β p).toLinearMap.ker)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hβ : ActualS3NativeCovectorSmoothInTrueCharts β)
    {ι : P → S3} {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn I₂ I₃ ∞ ι U)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : MapsTo ι U (actualStereo s hs).source) (hNew : MapsTo ι U (actualStereo t ht).source)
    {x : P} (hx : x ∈ U) (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0) :
    let D := fderiv ℝ (actualS3CharacteristicSurfaceGenerator α ι s hs) x
    let D' := fderiv ℝ (actualS3CharacteristicSurfaceGenerator β ι t ht) x
    (D'.det ≠ 0 ↔ D.det ≠ 0) ∧ (0 < D'.det ↔ 0 < D.det) ∧ (D'.det < 0 ↔ D.det < 0) := by
  obtain ⟨_,hN,hPos,hNeg,_⟩ := actual_s3_native_contact_plane_determines_both_surface_zero_det_signs
    α β hnα hK hα hβ hU hι s t hs ht hOld hNew hx hZero
  exact ⟨hN,hPos,hNeg⟩

#print axioms actual_equal_native_kernel_has_unique_genuine_smooth_nonzero_scalar
#print axioms actual_same_plane_same_surface_real_zero_and_signed_first_derivative
#print axioms actual_same_native_contact_plane_signs_independent_of_choice_of_defining_form
end ActualCannasCh11ContactGaugeAudit
