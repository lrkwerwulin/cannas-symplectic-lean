import CannasHarness.Chapter11ActualS3NativeSurfaceCharacteristicSingularTrace

/-! Independent literal checks of the original characteristic
intersection, orientation sign, and contact singularity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4900000

noncomputable section
namespace ActualCannasCh11P66NativeSurfaceCharacteristicRAW
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Set
open scoped Manifold ContDiff

local instance ch11SurfaceRAW_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11SurfaceRAW_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₂" => 𝓘(ℝ, Fin 2 → ℝ)
local notation "I₃" => 𝓘(ℝ, X)

theorem literal_signed_characteristic_area_contraction (l : (Fin 2 → ℝ) →L[ℝ] ℝ)
    (w : Fin 2 → ℝ) :
    actualSurfaceCharacteristicVector l 0 * w 1 - actualSurfaceCharacteristicVector l 1 * w 0 = l w :=
  actual_surface_characteristic_vector_contracts_standard_area l w

theorem literal_characteristic_intersection
    (α : NativeCotangentField) {ι : (Fin 2 → ℝ) → S3} {x : Fin 2 → ℝ}
    (hι : MDifferentiableAt I₂ I₃ ι x) (s : ℝ) (hs : s^2 = 1)
    (hx : ι x ∈ (actualStereo s hs).source)
    (hReg : actualS3CharacteristicSurfaceCovector α ι s hs x ≠ 0) :
    Submodule.span ℝ {mfderiv I₂ I₃ ι x (actualS3CharacteristicSurfaceGenerator α ι s hs x)} =
      LinearMap.range (mfderiv I₂ I₃ ι x).toLinearMap ⊓
        (α (ι x)).toLinearMap.ker :=
  actual_s3_characteristic_surface_generator_spans_native_intersection α hι s hs hx hReg

theorem literal_same_native_ext_derivative_gives_divergence
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hEq : ActualS3NativeCovectorHasTrueExterior α B)
    {ι : (Fin 2 → ℝ) → S3} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source) {x : Fin 2 → ℝ} (hx : x ∈ U) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    fderiv ℝ W x (actualSurfaceBasis 0) 0 + fderiv ℝ W x (actualSurfaceBasis 1) 1 =
      B (ι x) ![mfderiv I₂ I₃ ι x (actualSurfaceBasis 0),mfderiv I₂ I₃ ι x (actualSurfaceBasis 1)] :=
  actual_s3_characteristic_surface_divergence_is_true_native_two_form α B hα hEq hU hι s hs hChart hx

theorem literal_original_immersed_characteristic_zero_has_nonzero_divergence
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ) (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hEq : ActualS3NativeCovectorHasTrueExterior α (actualS3NativeVolumeContraction γ V))
    (hVol : ∀ p, γ p ≠ 0) (hPos : ∀ p, 0 < α p (V p))
    {ι : (Fin 2 → ℝ) → S3} {U : Set (Fin 2 → ℝ)} (hU : IsOpen U)
    (hι : ContMDiffOn I₂ I₃ ∞ ι U) (s : ℝ) (hs : s^2 = 1)
    (hChart : MapsTo ι U (actualStereo s hs).source) {x : Fin 2 → ℝ} (hx : x ∈ U)
    (hImm : Function.Injective (mfderiv I₂ I₃ ι x))
    (h₀ : actualS3CharacteristicSurfaceGenerator α ι s hs x = 0) :
    let W := actualS3CharacteristicSurfaceGenerator α ι s hs
    LinearMap.range (mfderiv I₂ I₃ ι x).toLinearMap = (α (ι x)).toLinearMap.ker ∧
      fderiv ℝ W x (actualSurfaceBasis 0) 0 + fderiv ℝ W x (actualSurfaceBasis 1) 1 ≠ 0 :=
  actual_s3_original_characteristic_generator_zero_has_nonzero_trace α γ V hα hγ hV hEq
    hVol hPos hU hι s hs hChart hx hImm h₀

#print axioms literal_signed_characteristic_area_contraction
#print axioms literal_characteristic_intersection
#print axioms literal_same_native_ext_derivative_gives_divergence
#print axioms literal_original_immersed_characteristic_zero_has_nonzero_divergence
end ActualCannasCh11P66NativeSurfaceCharacteristicRAW
