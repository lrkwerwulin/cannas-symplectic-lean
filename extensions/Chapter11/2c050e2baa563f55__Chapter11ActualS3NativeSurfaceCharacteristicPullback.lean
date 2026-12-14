import CannasHarness.Chapter11ActualSurfaceCharacteristicCoordinate

/-! An actual surface chart inside the original S³ contact manifold.
The real local characteristic generator pulls back the *same* native
α and represents the ambient intersection under the genuine mfderiv. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6900000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalVolumeContraction
open Set Function
open scoped Manifold ContDiff

local instance ch11SurfaceCharacteristic_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11SurfaceCharacteristic_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₂" => 𝓘(ℝ, ActualSurfaceCoord)
local notation "I₃" => 𝓘(ℝ, X)

def actualS3CharacteristicSurfaceDerivative (ι : ActualSurfaceCoord → S3) (x : ActualSurfaceCoord) :
    ActualSurfaceCoord →L[ℝ] ActualS3Tangent (ι x) :=
  mfderiv I₂ I₃ ι x

def actualS3CharacteristicSurfaceChartMap (ι : ActualSurfaceCoord → S3) (s : ℝ) (hs : s^2 = 1) :
    ActualSurfaceCoord → X :=
  (actualStereo s hs : S3 → X) ∘ ι

theorem actual_s3_characteristic_surface_chart_map_smooth
    {ι : ActualSurfaceCoord → S3} {U : Set ActualSurfaceCoord}
    (hι : ContMDiffOn I₂ I₃ ∞ ι U)
    (s : ℝ) (hs : s^2 = 1) (hChart : MapsTo ι U (actualStereo s hs).source) :
    ContDiffOn ℝ ∞ (actualS3CharacteristicSurfaceChartMap ι s hs) U := by
  have hAtl : actualStereo s hs ∈ atlas X S3 := ⟨s,hs,rfl⟩
  exact ((contMDiffOn_of_mem_maximalAtlas (I := I₃) (IsManifold.subset_maximalAtlas (I := I₃) (n := ∞) hAtl)).comp hι hChart).contDiffOn

theorem actual_s3_characteristic_surface_true_tangent_chart
    {ι : ActualSurfaceCoord → S3} {x : ActualSurfaceCoord} (hι : MDifferentiableAt I₂ I₃ ι x)
    (s : ℝ) (hs : s^2 = 1) (hx : ι x ∈ (actualStereo s hs).source) (v : ActualSurfaceCoord) :
    fderiv ℝ (actualS3CharacteristicSurfaceChartMap ι s hs) x v =
      actualStereoNativeTangentChart s hs (ι x) hx (actualS3CharacteristicSurfaceDerivative ι x v) := by
  have hd : MDifferentiableAt I₃ I₃ (actualStereo s hs : S3 → X) (ι x) :=
    (actual_stereo_is_genuine_manifold_chart s hs).mdifferentiableAt hx
  have h := mfderiv_comp x hd hι
  rw [mfderiv_eq_fderiv] at h
  exact congrArg (fun L : ActualSurfaceCoord →L[ℝ] X => L v) h

def actualSurfaceCoordinatePullbackCovector (F : ActualSurfaceCoord → X) (A : X → Cov)
    (x : ActualSurfaceCoord) : ActualSurfaceCov :=
  (A (F x)).comp (fderiv ℝ F x)

def actualS3CharacteristicSurfaceCovector
    (α : NativeCotangentField) (ι : ActualSurfaceCoord → S3) (s : ℝ) (hs : s^2 = 1)
    (x : ActualSurfaceCoord) : ActualSurfaceCov :=
  actualSurfaceCoordinatePullbackCovector (actualS3CharacteristicSurfaceChartMap ι s hs)
    (actualS3NativeCovectorPullback α s hs) x

theorem actual_s3_characteristic_surface_covector_is_literal_native_pullback
    (α : NativeCotangentField) {ι : ActualSurfaceCoord → S3} {x : ActualSurfaceCoord}
    (hι : MDifferentiableAt I₂ I₃ ι x) (s : ℝ) (hs : s^2 = 1)
    (hx : ι x ∈ (actualStereo s hs).source) :
    actualS3CharacteristicSurfaceCovector α ι s hs x =
      (α (ι x)).comp (actualS3CharacteristicSurfaceDerivative ι x) := by
  apply ContinuousLinearMap.ext
  intro v
  change actualS3NativeCovectorPullback α s hs ((actualStereo s hs) (ι x))
    (fderiv ℝ (actualS3CharacteristicSurfaceChartMap ι s hs) x v) =
    α (ι x) (actualS3CharacteristicSurfaceDerivative ι x v)
  rw [actual_s3_characteristic_surface_true_tangent_chart hι s hs hx v,
    actual_s3_native_covector_pullback_at_covered_point α s hs (ι x) hx]
  let D := actualStereoNativeTangentChart s hs (ι x) hx
  change α (ι x) (D.symm (D (actualS3CharacteristicSurfaceDerivative ι x v))) = _
  rw [D.symm_apply_apply]

theorem actual_s3_characteristic_surface_covector_smooth
    {α : NativeCotangentField} (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : ActualSurfaceCoord → S3} {U : Set ActualSurfaceCoord} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U)
    (s : ℝ) (hs : s^2 = 1) (hChart : MapsTo ι U (actualStereo s hs).source) :
    ContDiffOn ℝ ∞ (actualS3CharacteristicSurfaceCovector α ι s hs) U := by
  have hF := actual_s3_characteristic_surface_chart_map_smooth hι s hs hChart
  exact ((hα s hs).comp_contDiffOn hF).clm_comp (hF.fderiv_of_isOpen hU (by simp))

def actualS3CharacteristicSurfaceGenerator
    (α : NativeCotangentField) (ι : ActualSurfaceCoord → S3) (s : ℝ) (hs : s^2 = 1) :
    ActualSurfaceCoord → ActualSurfaceCoord :=
  fun x => actualSurfaceCharacteristicVector (actualS3CharacteristicSurfaceCovector α ι s hs x)

theorem actual_s3_characteristic_surface_generator_is_smooth_on_true_patch
    {α : NativeCotangentField} (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    {ι : ActualSurfaceCoord → S3} {U : Set ActualSurfaceCoord} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U)
    (s : ℝ) (hs : s^2 = 1) (hChart : MapsTo ι U (actualStereo s hs).source) :
    ContDiffOn ℝ ∞ (actualS3CharacteristicSurfaceGenerator α ι s hs) U :=
  actual_surface_characteristic_vector_smooth (actual_s3_characteristic_surface_covector_smooth
    hα hU hι s hs hChart)

theorem actual_s3_characteristic_surface_generator_spans_native_intersection
    (α : NativeCotangentField) {ι : ActualSurfaceCoord → S3} {x : ActualSurfaceCoord}
    (hι : MDifferentiableAt I₂ I₃ ι x) (s : ℝ) (hs : s^2 = 1)
    (hx : ι x ∈ (actualStereo s hs).source)
    (hReg : actualS3CharacteristicSurfaceCovector α ι s hs x ≠ 0) :
    Submodule.span ℝ {actualS3CharacteristicSurfaceDerivative ι x
      (actualS3CharacteristicSurfaceGenerator α ι s hs x)} =
    LinearMap.range (actualS3CharacteristicSurfaceDerivative ι x).toLinearMap ⊓
      actualS3NativeContactPlane α (ι x) := by
  let D := (actualS3CharacteristicSurfaceDerivative ι x).toLinearMap
  let A := actualS3CharacteristicSurfaceCovector α ι s hs x
  let W := actualS3CharacteristicSurfaceGenerator α ι s hs x
  change Submodule.span ℝ {D W} = LinearMap.range D ⊓ actualS3NativeContactPlane α (ι x)
  have hmap := Submodule.map_span D ({W} : Set ActualSurfaceCoord)
  rw [Set.image_singleton] at hmap
  rw [← hmap,show W = actualSurfaceCharacteristicVector A from rfl,
    actual_surface_characteristic_span_is_kernel A hReg]
  have he : A.toLinearMap.ker = (actualS3NativeContactPlane α (ι x)).comap D := by
    change (actualS3CharacteristicSurfaceCovector α ι s hs x).toLinearMap.ker = _
    rw [actual_s3_characteristic_surface_covector_is_literal_native_pullback α hι s hs hx]
    rfl
  rw [he]
  exact Submodule.map_comap_eq D _

theorem actual_s3_characteristic_surface_generator_nonzero_after_injective_derivative
    (α : NativeCotangentField) (ι : ActualSurfaceCoord → S3) (x : ActualSurfaceCoord)
    (s : ℝ) (hs : s^2 = 1)
    (hI : Function.Injective (actualS3CharacteristicSurfaceDerivative ι x))
    (hReg : actualS3CharacteristicSurfaceCovector α ι s hs x ≠ 0) :
    actualS3CharacteristicSurfaceDerivative ι x
      (actualS3CharacteristicSurfaceGenerator α ι s hs x) ≠ 0 := by
  intro h
  apply hReg
  apply (actual_surface_characteristic_vector_eq_zero_iff _).mp
  apply hI
  rw [map_zero]
  exact h

#print axioms actual_s3_characteristic_surface_chart_map_smooth
#print axioms actual_s3_characteristic_surface_true_tangent_chart
#print axioms actual_s3_characteristic_surface_covector_is_literal_native_pullback
#print axioms actual_s3_characteristic_surface_generator_is_smooth_on_true_patch
#print axioms actual_s3_characteristic_surface_generator_spans_native_intersection
#print axioms actual_s3_characteristic_surface_generator_nonzero_after_injective_derivative
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
