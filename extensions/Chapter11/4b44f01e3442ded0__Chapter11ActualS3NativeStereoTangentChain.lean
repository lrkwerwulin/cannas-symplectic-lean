import CannasHarness.Chapter11ActualS3TruePrimitiveOverlapClosed
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

/-! The exact chart differential of the actual unit S³ is a native
manifold tangent equivalence. The genuine derivative of the old
stereographic switch is the composite of these two native maps.
No comparison of Euclidean and manifold chart derivatives is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set Function
open scoped Manifold ContDiff

local instance : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

local notation "I₃" => 𝓘(ℝ, X)

abbrev ActualS3Tangent (p : S3) := TangentSpace I₃ p

theorem actual_stereo_is_genuine_manifold_chart (s : ℝ) (hs : s^2 = 1) :
    (actualStereo s hs).MDifferentiable I₃ I₃ :=
  mdifferentiable_of_mem_atlas (I := I₃)
    (show actualStereo s hs ∈ atlas X S3 from ⟨s,hs,rfl⟩)

def actualStereoNativeTangentChart (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    ActualS3Tangent p ≃L[ℝ] X :=
  ((actual_stereo_is_genuine_manifold_chart s hs).mfderiv hp).trans
    (NormedSpace.fromTangentSpace ((actualStereo s hs) p))

theorem actual_stereo_native_chart_forward (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (v : ActualS3Tangent p) :
    actualStereoNativeTangentChart s hs p hp v =
      NormedSpace.fromTangentSpace ((actualStereo s hs) p)
        (mfderiv I₃ I₃ (actualStereo s hs : S3 → X) p v) := rfl

theorem actual_stereo_native_chart_reverse (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (w : X) :
    (actualStereoNativeTangentChart s hs p hp).symm w =
      mfderiv I₃ I₃ (((actualStereo s hs).symm) : X → S3) ((actualStereo s hs) p)
        ((NormedSpace.fromTangentSpace ((actualStereo s hs) p)).symm w) := rfl

theorem actual_stereo_overlap_native_mfderiv_chain
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source)
    (hq : p ∈ (actualStereo (-s) ht).source) :
    fderiv ℝ (actualStereoSwitch s hs ht : X → X) ((actualStereo s hs) p) =
      (mfderiv I₃ I₃ (actualStereo (-s) ht : S3 → X) p).comp
        (mfderiv I₃ I₃ (((actualStereo s hs).symm) : X → S3) ((actualStereo s hs) p)) := by
  let a := actualStereo s hs
  let b := actualStereo (-s) ht
  have hA : MDifferentiableAt I₃ I₃ (a.symm : X → S3) (a p) :=
    (actual_stereo_is_genuine_manifold_chart s hs).mdifferentiableAt_symm (a.map_source hp)
  have hB : MDifferentiableAt I₃ I₃ (b : S3 → X) p :=
    (actual_stereo_is_genuine_manifold_chart (-s) ht).mdifferentiableAt hq
  have h := mfderiv_comp_of_eq (I := I₃) (I' := I₃) (I'' := I₃) hB hA (a.left_inv hp)
  rw [mfderiv_eq_fderiv, a.left_inv hp] at h
  rw [actualStereoSwitch,OpenPartialHomeomorph.coe_trans]
  exact h

theorem actual_stereo_overlap_native_tangent_equiv_chain
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source)
    (hq : p ∈ (actualStereo (-s) ht).source) :
    fderiv ℝ (actualStereoSwitch s hs ht : X → X) ((actualStereo s hs) p) =
      (actualStereoNativeTangentChart (-s) ht p hq : ActualS3Tangent p →L[ℝ] X).comp
        ((actualStereoNativeTangentChart s hs p hp).symm : X →L[ℝ] ActualS3Tangent p) := by
  apply ContinuousLinearMap.ext
  intro w
  exact congrArg (fun L : X →L[ℝ] X => L w)
    (actual_stereo_overlap_native_mfderiv_chain s hs ht p hp hq)

theorem actual_stereo_transition_intertwines_one_native_tangent
    (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source)
    (hq : p ∈ (actualStereo (-s) ht).source) (v : ActualS3Tangent p) :
    fderiv ℝ (actualStereoSwitch s hs ht : X → X) ((actualStereo s hs) p)
        (actualStereoNativeTangentChart s hs p hp v) =
      actualStereoNativeTangentChart (-s) ht p hq v := by
  rw [actual_stereo_overlap_native_tangent_equiv_chain s hs ht p hp hq,
    ContinuousLinearMap.comp_apply]
  change actualStereoNativeTangentChart (-s) ht p hq
    ((actualStereoNativeTangentChart s hs p hp).symm (actualStereoNativeTangentChart s hs p hp v)) = _
  rw [ContinuousLinearEquiv.symm_apply_apply]

#print axioms actual_stereo_is_genuine_manifold_chart
#print axioms actualStereoNativeTangentChart
#print axioms actual_stereo_native_chart_forward
#print axioms actual_stereo_native_chart_reverse
#print axioms actual_stereo_overlap_native_mfderiv_chain
#print axioms actual_stereo_overlap_native_tangent_equiv_chain
#print axioms actual_stereo_transition_intertwines_one_native_tangent
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
