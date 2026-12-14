import CannasHarness.Chapter11ActualS3NativeContactPlaneSplit

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ActualCannasCh11P66NativeContactPlaneSplitRAW
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
open scoped Manifold ContDiff

local instance ch11NativeContactPlaneSplitRAW_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeContactPlaneSplitRAW_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_original_s3_contact_plane_complement_and_same_unique_native_reeb
    (α : ∀ p : S3, (TangentSpace I₃ p) →L[ℝ] (Bundle.Trivial S3 ℝ) p)
    (γ : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 3]→L[ℝ] ℝ)
    (V : ∀ p : S3, TangentSpace I₃ p)
    (hα : ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualS3NativeCovectorPullback α s hs))
    (hγ : ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualNativeAltStereoPullback γ s hs))
    (hV : ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualS3NativeVectorInTrueStereo V s hs))
    (hEq : ∀ (s : ℝ) (hs : s^2 = 1),
      actualCoordinateExterior (actualS3NativeCovectorPullback α s hs) =
        actualNativeAltStereoPullback (actualS3NativeVolumeContraction γ V) s hs)
    (hVol : ∀ p, γ p ≠ 0) (hPos : ∀ p, 0 < α p (V p)) :
    let R : ∀ p : S3, TangentSpace I₃ p := fun p => ((α p (V p))⁻¹ : ℝ) • V p
    let B := actualS3NativeVolumeContraction γ V
    (∀ p, actualS3NativeTwoLeftKernel B p = Submodule.span ℝ {R p} ∧
      IsCompl (α p).toLinearMap.ker (Submodule.span ℝ {R p})) ∧
    (∀ (s : ℝ) (hs : s^2 = 1),
      ContDiff ℝ ∞ (actualS3NativeTangentEndInTrueStereo (actualS3NativeReebProjection α R) s hs) ∧
      ContDiff ℝ ∞ (actualS3NativeTangentEndInTrueStereo (actualS3NativeContactProjection α R) s hs)) ∧
    ∃! S : (∀ p : S3, TangentSpace I₃ p), (∀ p, α p (S p) = 1) ∧ ∀ p u, B p ![S p,u] = 0 :=
  actual_s3_native_positive_primitive_gives_smooth_contact_plane_split_and_unique_reeb α γ V
    hα hγ hV hEq hVol hPos

#print axioms actual_original_s3_contact_plane_complement_and_same_unique_native_reeb
end ActualCannasCh11P66NativeContactPlaneSplitRAW
