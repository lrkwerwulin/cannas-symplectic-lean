import CannasHarness.Chapter11ActualContactRescalingSignedAlgebra

/-! The contact rescaling correction is taken on the true tangent of the
original sphere. To identify its coordinate expression, differentiate the
actual local equality of the scalar with its forward-chart representative.
No separate degree-one native operator or older scalar d² is imported. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8700000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set Filter Function
open scoped Topology ContDiff Manifold
local notation "I₃" => 𝓘(ℝ, X)
local notation "I₁" => 𝓘(ℝ, ℝ)

local instance ch11ContactScaleChart_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11ContactScaleChart_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def actualS3ContactScaledCovector (f : S3 → ℝ) (α : NativeCotangentField) : NativeCotangentField :=
  fun p => f p • α p

def actualS3ContactScaleChartFunction (f : S3 → ℝ) (s : ℝ) (hs : s^2 = 1) : X → ℝ :=
  f ∘ ((actualStereo s hs).symm : X → S3)

def actualS3ContactScaleTangentCovector (f : S3 → ℝ) (p : S3) : NativeCotangentFiber p :=
  (NormedSpace.fromTangentSpace (f p)).toContinuousLinearMap.comp (mfderiv I₃ I₁ f p)

def actualS3NativeContactScaleWedgeCorrection (f : S3 → ℝ) (α : NativeCotangentField) :
    ActualNativeAlternatingField 2 :=
  fun p => actualTopologicalSignedWedgeOneOne (actualS3ContactScaleTangentCovector f p) (α p)

theorem actual_s3_contact_scale_covector_uses_true_stereographic_value
    (f : S3 → ℝ) (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) :
    actualS3NativeCovectorPullback (actualS3ContactScaledCovector f α) s hs =
      fun x => actualS3ContactScaleChartFunction f s hs x • actualS3NativeCovectorPullback α s hs x := by
  funext x
  apply ContinuousLinearMap.ext
  intro v
  rfl

theorem actual_s3_contact_scale_chart_function_is_smooth
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f) (s : ℝ) (hs : s^2 = 1) :
    ContDiff ℝ ∞ (actualS3ContactScaleChartFunction f s hs) := by
  let a := actualStereo s hs
  have hAtl : a ∈ atlas X S3 := ⟨s,hs,rfl⟩
  have hA := IsManifold.subset_maximalAtlas (I := I₃) (n := ∞) hAtl
  refine contDiff_iff_contDiffAt.2 (fun x => ?_)
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hInv : ContMDiffAt I₃ I₃ ∞ (a.symm : X → S3) x :=
    contMDiffAt_symm_of_mem_maximalAtlas hA hx
  exact ((hf (a.symm x)).comp x hInv).contDiffAt

theorem actual_s3_contact_scaled_covector_is_smooth_in_true_charts
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f)
    (α : NativeCotangentField)
    (hα : ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualS3NativeCovectorPullback α s hs)) :
    ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualS3NativeCovectorPullback (actualS3ContactScaledCovector f α) s hs) := by
  intro s hs
  rw [actual_s3_contact_scale_covector_uses_true_stereographic_value]
  exact (actual_s3_contact_scale_chart_function_is_smooth f hf s hs).smul (hα s hs)

private theorem actual_s3_contact_scale_true_forward_chart_derivative
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) (v : ActualS3Tangent p) :
    actualS3ContactScaleTangentCovector f p v =
      fderiv ℝ (actualS3ContactScaleChartFunction f s hs) (actualStereo s hs p)
        (actualStereoNativeTangentChart s hs p hp v) := by
  let a := actualStereo s hs
  let G := actualS3ContactScaleChartFunction f s hs
  have hG : MDifferentiableAt I₃ I₁ G (a p) :=
    ((actual_s3_contact_scale_chart_function_is_smooth f hf s hs).contDiffAt.differentiableAt
      (by simp)).mdifferentiableAt
  have hA : MDifferentiableAt I₃ I₃ (a : S3 → X) p :=
    (actual_stereo_is_genuine_manifold_chart s hs).mdifferentiableAt hp
  have hE : f =ᶠ[𝓝 p] G ∘ (a : S3 → X) := by
    filter_upwards [a.open_source.mem_nhds hp] with y hy
    change f y = f (a.symm (a y))
    rw [a.left_inv hy]
  have hFD : mfderiv I₃ I₁ f p = mfderiv I₃ I₁ (G ∘ (a : S3 → X)) p := hE.mfderiv_eq
  change mfderiv I₃ I₁ f p v = fderiv ℝ G (a p) (actualStereoNativeTangentChart s hs p hp v)
  rw [hFD,mfderiv_comp p hG hA,mfderiv_eq_fderiv,actual_stereo_native_chart_forward]
  rfl

theorem actual_s3_native_contact_scale_wedge_has_literal_signed_chart
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f)
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualNativeAltStereoPullback (actualS3NativeContactScaleWedgeCorrection f α) s hs x =
      actualTopologicalSignedWedgeOneOne (fderiv ℝ (actualS3ContactScaleChartFunction f s hs) x)
        (actualS3NativeCovectorPullback α s hs x) := by
  let a := actualStereo s hs
  let p := a.symm x
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hp : p ∈ a.source := a.symm.map_source hx
  let D := actualStereoNativeTangentChart s hs p hp
  have hax : a p = x := a.right_inv hx
  have hDer (v : X) : actualS3ContactScaleTangentCovector f p (D.symm v) =
      fderiv ℝ (actualS3ContactScaleChartFunction f s hs) x v := by
    have h := actual_s3_contact_scale_true_forward_chart_derivative f hf s hs p hp (D.symm v)
    change _ = fderiv ℝ (actualS3ContactScaleChartFunction f s hs) (a p) (D (D.symm v)) at h
    rwa [D.apply_symm_apply,hax] at h
  apply ContinuousAlternatingMap.ext
  intro u
  change actualTopologicalSignedWedgeOneOne (actualS3ContactScaleTangentCovector f p) (α p)
      (fun i => D.symm (u i)) = _
  rw [actual_topological_signed_one_one_slots,actual_topological_signed_one_one_slots,hDer (u 0),hDer (u 1)]
  rfl

#print axioms actual_s3_contact_scale_covector_uses_true_stereographic_value
#print axioms actual_s3_contact_scaled_covector_is_smooth_in_true_charts
#print axioms actual_s3_native_contact_scale_wedge_has_literal_signed_chart
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
