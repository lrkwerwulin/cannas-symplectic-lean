import CannasHarness.Chapter11ActualS3NativeVolumePullbackGerm

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ActualCannasCh11P65NativeVolumePullbackGermRAW
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
open scoped Manifold ContDiff Topology

local instance ch11NativeVolumePullbackGermRAW_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeVolumePullbackGermRAW_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_native_s3_germ_pullback_derivative_equals_true_intrinsic_exterior_of_contraction
    (γ : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 3]→L[ℝ] ℝ)
    (V : ∀ p : S3, TangentSpace I₃ p)
    (hγ : ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualNativeAltStereoPullback γ s hs))
    (hV : ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualS3NativeVectorInTrueStereo V s hs))
    (Φ : ℝ × S3 → S3) (s : ℝ) (hs : s^2 = 1) (p : S3)
    (hp : p ∈ (actualStereo s hs).source)
    (hΓ : ContDiffAt ℝ 2
      (fun z : ℝ × X => (actualStereo s hs) (Φ (z.1,(actualStereo s hs).symm z.2)))
      (0,(actualStereo s hs) p))
    (h0 : ∀ᶠ y in 𝓝 ((actualStereo s hs) p),
      Φ (0,(actualStereo s hs).symm y) = (actualStereo s hs).symm y)
    (hMotion : ∀ᶠ t : ℝ in 𝓝 0, Φ (t,p) ∈ (actualStereo s hs).source ∧
      MDifferentiableAt I₃ I₃ (fun q : S3 => Φ (t,q)) p)
    (hVelocity : ∀ᶠ y in 𝓝 ((actualStereo s hs) p),
      HasDerivAt (fun t : ℝ => (actualStereo s hs) (Φ (t,(actualStereo s hs).symm y)))
        (actualS3NativeVectorInTrueStereo V s hs y) 0) :
    deriv (fun t : ℝ => (γ (Φ (t,p))).compContinuousLinearMap
      ((mfderiv I₃ I₃ (fun q : S3 => Φ (t,q)) p).comp
        (actualStereoNativeTangentChart s hs p hp).symm.toContinuousLinearMap)) 0 =
      actualNativeAltStereoPullback
        (actualS3NativeExteriorTwo (actualS3NativeSmoothVolumeContraction γ V hγ hV))
        s hs ((actualStereo s hs) p) :=
  (actual_s3_native_local_pullback_derivative_is_exterior_contraction γ V hγ hV
    Φ s hs p hp hΓ h0 hMotion hVelocity).deriv

#print axioms actual_native_s3_germ_pullback_derivative_equals_true_intrinsic_exterior_of_contraction
end ActualCannasCh11P65NativeVolumePullbackGermRAW
