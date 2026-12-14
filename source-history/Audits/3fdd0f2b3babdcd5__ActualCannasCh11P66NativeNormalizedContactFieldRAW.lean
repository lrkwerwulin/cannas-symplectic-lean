import CannasHarness.Chapter11ActualS3NativeNormalizedContactField

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ActualCannasCh11P66NativeNormalizedContactFieldRAW
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
open scoped Manifold ContDiff

local instance ch11NativeNormalizedContactFieldRAW_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeNormalizedContactFieldRAW_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_native_s3_positive_primitive_normalization_has_the_literal_reeb_equations_and_volume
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
    let μ := actualS3NativeWedgeOneTwo α B
    (∀ p, α p (R p) = 1) ∧ (∀ p u, B p ![R p,u] = 0) ∧
      (∀ p, μ p ≠ 0) ∧
      actualS3NativeVolumeContraction μ R = B ∧
      actualS3NativeExteriorTwo (actualS3NativeSmoothVolumeContraction γ V hγ hV) = 0 := by
  obtain ⟨_,hUnit,hAn,_,hNV,hInsert,hClosed⟩ :=
    actual_s3_native_positive_primitive_gives_same_normalized_reeb_and_contact_volume α γ V
      hα hγ hV hEq hVol hPos
  exact ⟨hUnit,hAn,hNV,hInsert,hClosed⟩

#print axioms actual_native_s3_positive_primitive_normalization_has_the_literal_reeb_equations_and_volume
end ActualCannasCh11P66NativeNormalizedContactFieldRAW
