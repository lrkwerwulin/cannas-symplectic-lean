import CannasHarness.Chapter11ActualCharacteristicActualReparametrizedJet
import CannasHarness.Chapter11ActualS3NativeSurfaceCharacteristicSingularTrace

/-! Reparametrize the very same native embedded-surface contact covector.
The target chart choices may differ, while both denote the original native
field. At a true characteristic zero, the determinant sign of the actual
linearization is independent of the source orientation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8200000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set Function Filter
open scoped ContDiff Manifold Topology
local notation "P" => ActualSurfaceCoord
local notation "I₂" => 𝓘(ℝ, ActualSurfaceCoord)
local notation "I₃" => 𝓘(ℝ, X)

local instance ch11CharacteristicReparam_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11CharacteristicReparam_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem actual_s3_characteristic_native_derivative_reparametrizes
    {ι : P → S3} {φ : P → P} {x : P}
    (hι : MDifferentiableAt I₂ I₃ ι (φ x)) (hφ : DifferentiableAt ℝ φ x) :
    actualS3CharacteristicSurfaceDerivative (ι ∘ φ) x =
      (actualS3CharacteristicSurfaceDerivative ι (φ x)).comp (fderiv ℝ φ x) := by
  change mfderiv I₂ I₃ (ι ∘ φ) x = (mfderiv I₂ I₃ ι (φ x)).comp (fderiv ℝ φ x)
  rw [mfderiv_comp x hι hφ.mdifferentiableAt,mfderiv_eq_fderiv]
  rfl

theorem actual_s3_characteristic_native_covector_reparametrizes
    (α : NativeCotangentField) {ι : P → S3} {φ : P → P} {x : P}
    (hι : MDifferentiableAt I₂ I₃ ι (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : ι (φ x) ∈ (actualStereo s hs).source)
    (hNew : (ι ∘ φ) x ∈ (actualStereo t ht).source) :
    actualS3CharacteristicSurfaceCovector α (ι ∘ φ) t ht x =
      (actualS3CharacteristicSurfaceCovector α ι s hs (φ x)).comp (fderiv ℝ φ x) := by
  rw [actual_s3_characteristic_surface_covector_is_literal_native_pullback α
      (hι.comp x hφ.mdifferentiableAt) t ht hNew,
    actual_s3_characteristic_surface_covector_is_literal_native_pullback α hι s hs hOld,
    actual_s3_characteristic_native_derivative_reparametrizes hι hφ]
  rfl

theorem actual_s3_characteristic_native_generator_reparametrizes
    (α : NativeCotangentField) {ι : P → S3} {φ : P → P} {x : P}
    (hι : MDifferentiableAt I₂ I₃ ι (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : ι (φ x) ∈ (actualStereo s hs).source)
    (hNew : (ι ∘ φ) x ∈ (actualStereo t ht).source) :
    actualS3CharacteristicSurfaceGenerator α (ι ∘ φ) t ht x =
      actualSurfaceCofactor (fderiv ℝ φ x) (actualS3CharacteristicSurfaceGenerator α ι s hs (φ x)) := by
  change actualSurfaceCharacteristicVector (actualS3CharacteristicSurfaceCovector α (ι ∘ φ) t ht x) =
    actualSurfaceCofactor (fderiv ℝ φ x)
      (actualSurfaceCharacteristicVector (actualS3CharacteristicSurfaceCovector α ι s hs (φ x)))
  rw [actual_s3_characteristic_native_covector_reparametrizes α hι hφ s t hs ht hOld hNew]
  exact actual_surface_generator_of_pulled_back_covector _ _

theorem actual_s3_characteristic_true_tangent_generator_rescales_by_signed_det
    (α : NativeCotangentField) {ι : P → S3} {φ : P → P} {x : P}
    (hι : MDifferentiableAt I₂ I₃ ι (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : ι (φ x) ∈ (actualStereo s hs).source)
    (hNew : (ι ∘ φ) x ∈ (actualStereo t ht).source) :
    actualS3CharacteristicSurfaceDerivative (ι ∘ φ) x
      (actualS3CharacteristicSurfaceGenerator α (ι ∘ φ) t ht x) =
      (fderiv ℝ φ x).det • (actualS3CharacteristicSurfaceDerivative ι (φ x)
        (actualS3CharacteristicSurfaceGenerator α ι s hs (φ x))) := by
  rw [actual_s3_characteristic_native_generator_reparametrizes α hι hφ s t hs ht hOld hNew,
    actual_s3_characteristic_native_derivative_reparametrizes hι hφ]
  let D := actualS3CharacteristicSurfaceDerivative ι (φ x)
  let A := fderiv ℝ φ x
  let W := actualS3CharacteristicSurfaceGenerator α ι s hs (φ x)
  change D (A (actualSurfaceCofactor A W)) = A.det • D W
  rw [actual_surface_operator_times_cofactor,map_smul]

theorem actual_s3_characteristic_true_zero_is_reparametrization_invariant
    (α : NativeCotangentField) {ι : P → S3} {φ : P → P} {x : P}
    (hι : MDifferentiableAt I₂ I₃ ι (φ x)) (hφ : DifferentiableAt ℝ φ x)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : ι (φ x) ∈ (actualStereo s hs).source)
    (hNew : (ι ∘ φ) x ∈ (actualStereo t ht).source)
    (hA : (fderiv ℝ φ x).det ≠ 0) :
    actualS3CharacteristicSurfaceGenerator α (ι ∘ φ) t ht x = 0 ↔
      actualS3CharacteristicSurfaceGenerator α ι s hs (φ x) = 0 := by
  rw [actual_s3_characteristic_native_generator_reparametrizes α hι hφ s t hs ht hOld hNew]
  have hC : (actualSurfaceCofactor (fderiv ℝ φ x)).det ≠ 0 := by
    rwa [actual_surface_cofactor_det_eq_true_det]
  let A := (actualSurfaceCofactor (fderiv ℝ φ x)).toContinuousLinearEquivOfDetNeZero hC
  constructor
  · intro hz
    apply A.injective
    rw [map_zero]
    exact hz
  · intro hz
    rw [hz,map_zero]

theorem actual_s3_characteristic_zero_reparametrized_jet_det_and_trace
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : P → S3} {φ : P → P} {U V : Set P}
    (hU : IsOpen U) (hV : IsOpen V) (hι : ContMDiffOn I₂ I₃ ∞ ι U)
    (hφ : ContDiffOn ℝ ∞ φ V) (hMap : MapsTo φ V U)
    (s t : ℝ) (hs : s^2 = 1) (ht : t^2 = 1)
    (hOld : MapsTo ι U (actualStereo s hs).source)
    (hNew : MapsTo (ι ∘ φ) V (actualStereo t ht).source)
    {x : P} (hx : x ∈ V) (hZero : actualS3CharacteristicSurfaceGenerator α ι s hs (φ x) = 0) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    let Wφ := actualS3CharacteristicSurfaceGenerator α (ι ∘ φ) t ht
    let A := fderiv ℝ φ x
    let D := fderiv ℝ W (φ x)
    fderiv ℝ Wφ x = (actualSurfaceCofactor A).comp (D.comp A) ∧
      (fderiv ℝ Wφ x).det = A.det^2 * D.det ∧
      actualSurfaceCharacteristicDivergence Wφ x =
        A.det * actualSurfaceCharacteristicDivergence W (φ x) := by
  let W := actualS3CharacteristicSurfaceGenerator α ι s hs
  let Wφ := actualS3CharacteristicSurfaceGenerator α (ι ∘ φ) t ht
  let A := fderiv ℝ φ x
  let D := fderiv ℝ W (φ x)
  have hd (y : P) (hy : y ∈ V) : MDifferentiableAt I₂ I₃ ι (φ y) :=
    (hι.contMDiffAt (hU.mem_nhds (hMap hy))).mdifferentiableAt (by simp)
  have hf (y : P) (hy : y ∈ V) : DifferentiableAt ℝ φ y :=
    (hφ.contDiffAt (hV.mem_nhds hy)).differentiableAt (by simp)
  have hG : Wφ =ᶠ[𝓝 x] fun y => actualSurfaceCofactor (fderiv ℝ φ y) (W (φ y)) := by
    filter_upwards [hV.mem_nhds hx] with y hy
    exact actual_s3_characteristic_native_generator_reparametrizes α (hd y hy) (hf y hy)
      s t hs ht (hOld (hMap hy)) (hNew hy)
  have hD : DifferentiableAt ℝ W (φ x) :=
    ((actual_s3_characteristic_surface_generator_is_smooth_on_true_patch hα hU hι s hs hOld).contDiffAt
      (hU.mem_nhds (hMap hx))).differentiableAt (by simp)
  have hφ2 : ContDiffAt ℝ 2 φ x := (hφ.contDiffAt (hV.mem_nhds hx)).of_le ENat.LEInfty.out
  have hJet : fderiv ℝ Wφ x = (actualSurfaceCofactor A).comp (D.comp A) :=
    actual_surface_zero_jet_transforms_by_true_cofactor hφ2 hD hZero hG
  refine ⟨hJet,?_,?_⟩
  · change (fderiv ℝ Wφ x).det = A.det^2 * D.det
    rw [hJet,actual_surface_cofactor_sandwich_det]
  · change actualSurfaceCofactorLinearTrace (fderiv ℝ Wφ x) =
      A.det * actualSurfaceCofactorLinearTrace D
    rw [hJet,actual_surface_cofactor_sandwich_trace]

theorem actual_s3_characteristic_zero_reparametrization_preserves_both_det_signs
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
    Wφ x = 0 ∧ (D'.det = 0 ↔ D.det = 0) ∧
      (0 < D'.det ↔ 0 < D.det) ∧ (D'.det < 0 ↔ D.det < 0) ∧
      (actualSurfaceCharacteristicDivergence Wφ x = 0 ↔
        actualSurfaceCharacteristicDivergence W (φ x) = 0) := by
  obtain ⟨_,hDet,hTr⟩ := actual_s3_characteristic_zero_reparametrized_jet_det_and_trace
    α hα hU hV hι hφ hMap s t hs ht hOld hNew hx hZero
  obtain ⟨hDeg,hPos,hNeg⟩ := actual_surface_scaled_squared_det_preserves_both_signs hA hDet
  have hi := (hι.contMDiffAt (hU.mem_nhds (hMap hx))).mdifferentiableAt (by simp)
  have hf := (hφ.contDiffAt (hV.mem_nhds hx)).differentiableAt (by simp)
  have hZ := (actual_s3_characteristic_true_zero_is_reparametrization_invariant α hi hf
    s t hs ht (hOld (hMap hx)) (hNew hx) hA).mpr hZero
  refine ⟨hZ,hDeg,hPos,hNeg,?_⟩
  rw [hTr]
  exact ⟨fun h => (mul_eq_zero.mp h).resolve_left hA,fun h => by rw [h,mul_zero]⟩

#print axioms actual_s3_characteristic_native_derivative_reparametrizes
#print axioms actual_s3_characteristic_native_covector_reparametrizes
#print axioms actual_s3_characteristic_native_generator_reparametrizes
#print axioms actual_s3_characteristic_true_tangent_generator_rescales_by_signed_det
#print axioms actual_s3_characteristic_true_zero_is_reparametrization_invariant
#print axioms actual_s3_characteristic_zero_reparametrized_jet_det_and_trace
#print axioms actual_s3_characteristic_zero_reparametrization_preserves_both_det_signs
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
