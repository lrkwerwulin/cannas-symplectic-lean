import CannasHarness.Chapter11ActualS3NativeExteriorOne

/-! Actual native manifold differential of a smooth real scalar
function on the original unit S³, followed by the verified intrinsic
pointwise exterior. The literal scalar Hessian cancellation is
transported using the true manifold derivative chain. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4900000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set Function Bundle
open scoped Manifold ContDiff

local instance : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_s3_native_covector_value_recovers_from_own_stereo_pullback
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    α p = actualS3NativeCovectorLift (actualS3NativeCovectorPullback α s hs) s hs p hp := by
  unfold actualS3NativeCovectorLift
  rw [actual_s3_native_covector_pullback_at_covered_point α s hs p hp]
  apply ContinuousLinearMap.ext
  intro v
  let D := actualStereoNativeTangentChart s hs p hp
  change α p v = α p (D.symm (D v))
  rw [ContinuousLinearEquiv.symm_apply_apply]

theorem actual_s3_native_covector_smooth_of_both_own_stereo_pullbacks
    (α : NativeCotangentField)
    (hN : ContDiff ℝ ∞ (actualS3NativeCovectorPullback α 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (actualS3NativeCovectorPullback α (-1) actualSouthSign)) :
    ActualS3NativeCovectorSmooth α := by
  intro p
  rcases actual_s3_preferred_stereo_is_one_of_opposite_signs 1 actualNorthSign actualSouthSign p with hc | hc
  · exact actual_s3_native_covector_section_smooth_at_preferred_stereo 1 actualNorthSign p hc hN
      (actual_s3_native_covector_value_recovers_from_own_stereo_pullback α 1 actualNorthSign)
  · exact actual_s3_native_covector_section_smooth_at_preferred_stereo (-1) actualSouthSign p hc hS
      (actual_s3_native_covector_value_recovers_from_own_stereo_pullback α (-1) actualSouthSign)

def actualS3NativeRealDifferential (f : S3 → ℝ) (p : S3) : NativeCotangentFiber p :=
  (NormedSpace.fromTangentSpace (f p)).toContinuousLinearMap.comp
    (mfderiv I₃ (𝓘(ℝ, ℝ)) f p)

theorem actual_s3_smooth_scalar_in_literal_stereographic_chart
    {f : S3 → ℝ} (hf : ContMDiff I₃ (𝓘(ℝ, ℝ)) ∞ f) (s : ℝ) (hs : s^2 = 1) :
    ContDiff ℝ ∞ (f ∘ ((actualStereo s hs).symm : X → S3)) := by
  refine contDiff_iff_contDiffAt.mpr ?_
  intro x
  exact ((hf ((actualStereo s hs).symm x)).comp x
    (actual_s3_true_stereo_inverse_contMDiffAt s hs x)).contDiffAt

theorem actual_s3_native_real_differential_in_true_stereo
    {f : S3 → ℝ} (hf : ContMDiff I₃ (𝓘(ℝ, ℝ)) ∞ f) (s : ℝ) (hs : s^2 = 1) :
    actualS3NativeCovectorPullback (actualS3NativeRealDifferential f) s hs =
      fderiv ℝ (f ∘ ((actualStereo s hs).symm : X → S3)) := by
  let a := actualStereo s hs
  funext x
  let p := a.symm x
  have hxa : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hp : p ∈ a.source := a.symm.map_source hxa
  have hax : a p = x := a.right_inv hxa
  rw [← hax,actual_s3_native_covector_pullback_at_covered_point (actualS3NativeRealDifferential f) s hs p hp]
  have hf' : MDifferentiableAt I₃ (𝓘(ℝ, ℝ)) f p := (hf p).mdifferentiableAt (by simp)
  have hd : MDifferentiableAt I₃ I₃ (a.symm : X → S3) (a p) :=
    (actual_s3_true_stereo_inverse_contMDiffAt s hs (a p)).mdifferentiableAt (by simp)
  have hh := mfderiv_comp_of_eq (I := I₃) (I' := I₃) (I'' := 𝓘(ℝ, ℝ)) hf' hd (a.left_inv hp)
  rw [mfderiv_eq_fderiv,a.left_inv hp] at hh
  apply ContinuousLinearMap.ext
  intro v
  change actualS3NativeRealDifferential f p ((actualStereoNativeTangentChart s hs p hp).symm v) =
    fderiv ℝ (f ∘ (a.symm : X → S3)) (a p) v
  rw [actual_stereo_native_chart_reverse]
  exact (congrArg (fun L : X →L[ℝ] ℝ => L v) hh).symm

theorem actual_s3_native_real_differential_is_genuinely_smooth
    {f : S3 → ℝ} (hf : ContMDiff I₃ (𝓘(ℝ, ℝ)) ∞ f) :
    ActualS3NativeCovectorSmooth (actualS3NativeRealDifferential f) := by
  apply actual_s3_native_covector_smooth_of_both_own_stereo_pullbacks
  · rw [actual_s3_native_real_differential_in_true_stereo hf]
    exact (actual_s3_smooth_scalar_in_literal_stereographic_chart hf 1 actualNorthSign).fderiv_right (by simp)
  · rw [actual_s3_native_real_differential_in_true_stereo hf]
    exact (actual_s3_smooth_scalar_in_literal_stereographic_chart hf (-1) actualSouthSign).fderiv_right (by simp)

def actualS3NativeSmoothRealDifferential {f : S3 → ℝ} (hf : ContMDiff I₃ (𝓘(ℝ, ℝ)) ∞ f) :
    ActualS3SmoothNativeOneForm :=
  ⟨actualS3NativeRealDifferential f,actual_s3_native_real_differential_is_genuinely_smooth hf⟩

theorem actual_coordinate_exterior_of_real_differential_is_zero
    {f : X → ℝ} (hf : ContDiff ℝ ∞ f) (x : X) :
    actualCoordinateExterior (fderiv ℝ f) x = 0 := by
  have hh : ContDiffAt ℝ 2 f x := contDiffAt_infty.1 hf.contDiffAt 2
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hh.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hS := hh.isSymmSndFDerivAt (by simp)
  apply ContinuousAlternatingMap.ext
  intro u
  rw [actual_coordinate_exterior_on_slots hd]
  change fderiv ℝ (fderiv ℝ f) x (u 0) (u 1) - fderiv ℝ (fderiv ℝ f) x (u 1) (u 0) = 0
  rw [hS.eq (u 0) (u 1),sub_self]

theorem actual_s3_native_real_differential_exterior_chart_is_zero
    {f : S3 → ℝ} (hf : ContMDiff I₃ (𝓘(ℝ, ℝ)) ∞ f) (s : ℝ) (hs : s^2 = 1) :
    actualS3NativeOneExteriorChart (actualS3NativeSmoothRealDifferential hf) s hs = (fun _ => 0) := by
  funext x
  change actualCoordinateExterior (actualS3NativeCovectorPullback (actualS3NativeRealDifferential f) s hs) x = 0
  rw [actual_s3_native_real_differential_in_true_stereo hf]
  exact actual_coordinate_exterior_of_real_differential_is_zero
    (actual_s3_smooth_scalar_in_literal_stereographic_chart hf s hs) x

theorem actual_s3_d_squared_on_smooth_native_real_functions
    {f : S3 → ℝ} (hf : ContMDiff I₃ (𝓘(ℝ, ℝ)) ∞ f) :
    actualS3NativeExteriorOne (actualS3NativeSmoothRealDifferential hf) = 0 := by
  symm
  refine actual_s3_native_exterior_one_uniquely_characterized (actualS3NativeSmoothRealDifferential hf) 0 ?_ ?_
  · rw [actual_s3_native_real_differential_exterior_chart_is_zero hf]
    funext x
    apply ContinuousAlternatingMap.ext
    intro u
    rfl
  · rw [actual_s3_native_real_differential_exterior_chart_is_zero hf]
    funext x
    apply ContinuousAlternatingMap.ext
    intro u
    rfl

#print axioms actual_s3_native_covector_value_recovers_from_own_stereo_pullback
#print axioms actual_s3_native_covector_smooth_of_both_own_stereo_pullbacks
#print axioms actual_s3_smooth_scalar_in_literal_stereographic_chart
#print axioms actual_s3_native_real_differential_in_true_stereo
#print axioms actual_s3_native_real_differential_is_genuinely_smooth
#print axioms actual_coordinate_exterior_of_real_differential_is_zero
#print axioms actual_s3_native_real_differential_exterior_chart_is_zero
#print axioms actual_s3_d_squared_on_smooth_native_real_functions
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
