import CannasHarness.Chapter11ActualS3NativeContactGaugeSmooth
import CannasHarness.Chapter11ActualS3NativeSurfaceCharacteristicSingularTrace
import CannasHarness.Chapter11ActualCharacteristicActualReparametrizedJet

/-! The ambient contact plane, rather than a choice of one of its real
defining covectors, determines the actual surface zero and the determinant
sign of the true first jet there. No sign of the gauge is required. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8200000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set Filter Function
open scoped ContDiff Manifold Topology

local notation "P" => ActualSurfaceCoord
local notation "I₂" => 𝓘(ℝ, ActualSurfaceCoord)
local notation "I₃" => 𝓘(ℝ, X)
local instance ch11CharacteristicGaugeJet_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11CharacteristicGaugeJet_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem actual_surface_characteristic_vector_real_smul (c : ℝ) (A : ActualSurfaceCov) :
    actualSurfaceCharacteristicVector (c • A) = c • actualSurfaceCharacteristicVector A := by
  funext i
  fin_cases i
  · rfl
  · change -(c * A (actualSurfaceBasis 0)) = c * (-(A (actualSurfaceBasis 0)))
    ring

theorem actual_s3_characteristic_surface_same_contact_plane_covector_scales
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p)
    {ι : P → S3} {x : P} (hι : MDifferentiableAt I₂ I₃ ι x)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : ι x ∈ (actualStereo s hs).source) (hNew : ι x ∈ (actualStereo t ht).source) :
    actualS3CharacteristicSurfaceCovector β ι t ht x =
      actualS3NativeSamePlaneGauge α β hnα hK (ι x) • actualS3CharacteristicSurfaceCovector α ι s hs x := by
  rw [actual_s3_characteristic_surface_covector_is_literal_native_pullback β hι t ht hNew,
    actual_s3_characteristic_surface_covector_is_literal_native_pullback α hι s hs hOld,
    actual_s3_native_same_plane_gauge_recovers_true_covector α β hnα hK (ι x)]
  rfl

theorem actual_s3_characteristic_surface_same_contact_plane_generator_scales
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p)
    {ι : P → S3} {x : P} (hι : MDifferentiableAt I₂ I₃ ι x)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : ι x ∈ (actualStereo s hs).source) (hNew : ι x ∈ (actualStereo t ht).source) :
    actualS3CharacteristicSurfaceGenerator β ι t ht x =
      actualS3NativeSamePlaneGauge α β hnα hK (ι x) • actualS3CharacteristicSurfaceGenerator α ι s hs x := by
  change actualSurfaceCharacteristicVector (actualS3CharacteristicSurfaceCovector β ι t ht x) =
    actualS3NativeSamePlaneGauge α β hnα hK (ι x) •
      actualSurfaceCharacteristicVector (actualS3CharacteristicSurfaceCovector α ι s hs x)
  rw [actual_s3_characteristic_surface_same_contact_plane_covector_scales α β hnα hK hι s t hs ht hOld hNew,
    actual_surface_characteristic_vector_real_smul]

theorem actual_s3_characteristic_surface_same_contact_plane_has_same_true_zero
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p)
    {ι : P → S3} {x : P} (hι : MDifferentiableAt I₂ I₃ ι x)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : ι x ∈ (actualStereo s hs).source) (hNew : ι x ∈ (actualStereo t ht).source) :
    (actualS3CharacteristicSurfaceGenerator β ι t ht x = 0 ↔
      actualS3CharacteristicSurfaceGenerator α ι s hs x = 0) := by
  rw [actual_s3_characteristic_surface_same_contact_plane_generator_scales α β hnα hK hι s t hs ht hOld hNew]
  have hg := actual_s3_native_same_plane_gauge_nonzero_everywhere α β hnα hK (ι x)
  exact ⟨fun h => (smul_eq_zero.mp h).resolve_left hg,fun h => by rw [h,smul_zero]⟩

theorem actual_surface_true_operator_det_scaled_in_real_dim_two (c : ℝ) (A : P →L[ℝ] P) :
    (c • A).det = c^2 * A.det := by
  have h : Module.finrank ℝ P = 2 := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin 2)),Fintype.card_fin]
  change LinearMap.det (c • A.toLinearMap) = c^2 * A.toLinearMap.det
  rw [LinearMap.det_smul,h]

theorem actual_s3_characteristic_surface_gauge_true_zero_jet_det_and_trace
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hβ : ActualS3NativeCovectorSmoothInTrueCharts β)
    {ι : P → S3} {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn I₂ I₃ ∞ ι U)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : MapsTo ι U (actualStereo s hs).source) (hNew : MapsTo ι U (actualStereo t ht).source)
    {x : P} (hx : x ∈ U) (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0) :
    let A := actualS3CharacteristicSurfaceGenerator α ι s hs
    let B := actualS3CharacteristicSurfaceGenerator β ι t ht
    let c := actualS3NativeSamePlaneGauge α β hnα hK (ι x)
    fderiv ℝ B x = c • fderiv ℝ A x ∧
      (fderiv ℝ B x).det = c^2 * (fderiv ℝ A x).det ∧
      actualSurfaceCharacteristicDivergence B x = c * actualSurfaceCharacteristicDivergence A x := by
  let A := actualS3CharacteristicSurfaceGenerator α ι s hs
  let B := actualS3CharacteristicSurfaceGenerator β ι t ht
  let g := actualS3NativeSamePlaneGauge α β hnα hK
  let f := g ∘ ι
  have hG := actual_s3_native_same_plane_gauge_is_true_global_manifold_smooth α β hnα hα hβ hK
  have hFA : DifferentiableAt ℝ f x :=
    ((hG (ι x)).comp x (hι.contMDiffAt (hU.mem_nhds hx))).contDiffAt.differentiableAt (by simp)
  have hAA : DifferentiableAt ℝ A x :=
    ((actual_s3_characteristic_surface_generator_is_smooth_on_true_patch hα hU hι s hs hOld).contDiffAt
      (hU.mem_nhds hx)).differentiableAt (by simp)
  have hE : B =ᶠ[𝓝 x] fun y => f y • A y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    have hyι := (hι.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    exact actual_s3_characteristic_surface_same_contact_plane_generator_scales
      α β hnα hK hyι s t hs ht (hOld hy) (hNew hy)
  have hf : fderiv ℝ B x = (f x) • fderiv ℝ A x := by
    rw [hE.fderiv_eq,fderiv_fun_smul hFA hAA]
    have hZ : A x = 0 := hZero
    have hS : (fderiv ℝ f x).smulRight (A x) = 0 := by
      rw [hZ]
      apply ContinuousLinearMap.ext
      intro v
      change (fderiv ℝ f x v) • (0 : P) = 0
      rw [smul_zero]
    rw [hS,add_zero]
  refine ⟨hf,?_,?_⟩
  · change (fderiv ℝ B x).det = (f x)^2 * (fderiv ℝ A x).det
    rw [hf,actual_surface_true_operator_det_scaled_in_real_dim_two]
  · change fderiv ℝ B x (actualSurfaceBasis 0) 0 + fderiv ℝ B x (actualSurfaceBasis 1) 1 =
      f x * (fderiv ℝ A x (actualSurfaceBasis 0) 0 + fderiv ℝ A x (actualSurfaceBasis 1) 1)
    rw [hf]
    change f x * fderiv ℝ A x (actualSurfaceBasis 0) 0 + f x * fderiv ℝ A x (actualSurfaceBasis 1) 1 =
      f x * (fderiv ℝ A x (actualSurfaceBasis 0) 0 + fderiv ℝ A x (actualSurfaceBasis 1) 1)
    ring

theorem actual_s3_native_contact_plane_determines_both_surface_zero_det_signs
    (α β : NativeCotangentField) (hnα : ∀ p, α p ≠ 0)
    (hK : ∀ p, actualS3NativeContactPlane α p = actualS3NativeContactPlane β p)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hβ : ActualS3NativeCovectorSmoothInTrueCharts β)
    {ι : P → S3} {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn I₂ I₃ ∞ ι U)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : MapsTo ι U (actualStereo s hs).source) (hNew : MapsTo ι U (actualStereo t ht).source)
    {x : P} (hx : x ∈ U) (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0) :
    let A := actualS3CharacteristicSurfaceGenerator α ι s hs
    let B := actualS3CharacteristicSurfaceGenerator β ι t ht
    let D := fderiv ℝ A x
    let D' := fderiv ℝ B x
    B x = 0 ∧ (D'.det ≠ 0 ↔ D.det ≠ 0) ∧
      (0 < D'.det ↔ 0 < D.det) ∧ (D'.det < 0 ↔ D.det < 0) ∧
      (actualSurfaceCharacteristicDivergence B x = 0 ↔ actualSurfaceCharacteristicDivergence A x = 0) := by
  obtain ⟨_,hDet,hTr⟩ := actual_s3_characteristic_surface_gauge_true_zero_jet_det_and_trace
    α β hnα hK hα hβ hU hι s t hs ht hOld hNew hx hZero
  have hn := actual_s3_native_same_plane_gauge_nonzero_everywhere α β hnα hK (ι x)
  obtain ⟨hD,hP,hN⟩ := actual_surface_scaled_squared_det_preserves_both_signs hn hDet
  have hιx := (hι.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have hZ := (actual_s3_characteristic_surface_same_contact_plane_has_same_true_zero
    α β hnα hK hιx s t hs ht (hOld hx) (hNew hx)).mpr hZero
  refine ⟨hZ,not_congr hD,hP,hN,?_⟩
  rw [hTr]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hn,fun h => by rw [h,mul_zero]⟩

#print axioms actual_surface_characteristic_vector_real_smul
#print axioms actual_s3_characteristic_surface_same_contact_plane_covector_scales
#print axioms actual_s3_characteristic_surface_same_contact_plane_generator_scales
#print axioms actual_s3_characteristic_surface_same_contact_plane_has_same_true_zero
#print axioms actual_surface_true_operator_det_scaled_in_real_dim_two
#print axioms actual_s3_characteristic_surface_gauge_true_zero_jet_det_and_trace
#print axioms actual_s3_native_contact_plane_determines_both_surface_zero_det_signs
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
