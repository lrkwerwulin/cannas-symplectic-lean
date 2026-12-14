import CannasHarness.Chapter11ActualS3NativeContactTrivializationArea

/-! Independent literal checks: not a new topology on the contact
fibers, and not a theorem about an abstractly isomorphic bundle. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000

noncomputable section
namespace ActualCannasCh11P66NativeContactTrivializationRAW
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalVolumeContraction
open Ch11ActualS3NativeTangent Bundle Set
open scoped Manifold ContDiff

local instance ch11ContactTrivRAW_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11ContactTrivRAW_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def literal_subspace_source_product
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (c : S3) (hc : chartAt X c = actualStereo s hs) :
    {z : {v : TangentBundle (𝓘(ℝ, X)) S3 // α v.1 v.2 = 0} //
      z.1.1 ∈ (actualStereo s hs).source ∧
      actualS3NativeCovectorPullback α s hs ((actualStereo s hs) z.1.1) (coordinateBasis3 j) ≠ 0} ≃ₜ
    {p : S3 // p ∈ (actualStereo s hs).source ∧
      actualS3NativeCovectorPullback α s hs ((actualStereo s hs) p) (coordinateBasis3 j) ≠ 0} ×
    (Fin 2 → ℝ) :=
  actualS3NativeContactWindowHomeomorph α hα s hs j c hc

theorem literal_local_mathlib_trivialization_has_same_tangent_derivative
    (α : NativeCotangentField) (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (c p : S3) (hc : chartAt X c = actualStereo s hs)
    (v : TangentSpace (𝓘(ℝ, X)) p) (hv : α p v = 0)
    (hp : p ∈ (actualStereo s hs).source)
    (hj : actualS3NativeCovectorPullback α s hs ((actualStereo s hs) p) (coordinateBasis3 j) ≠ 0) :
    let e : Trivialization (Fin 2 → ℝ)
        (fun z : {w : TangentBundle (𝓘(ℝ, X)) S3 // α w.1 w.2 = 0} => z.1.1) :=
      actualS3NativeContactBundleTrivialization α hα s hs j c hc
    e ⟨⟨p,v⟩,hv⟩ =
      (p,fun i : Fin 2 => actualStereoNativeTangentChart s hs p hp v (j.succAbove i)) :=
  actual_s3_native_contact_bundle_trivialization_is_actual_retained_coordinates α hα s hs j c hc
    ⟨⟨p,v⟩,hv⟩ ⟨hp,hj⟩

def literal_local_fiber_linear_coordinates
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (j : Fin 3)
    (p : actualS3NativeContactBaseWindow α s hs j) :
    (α p).toLinearMap.ker ≃L[ℝ] (Fin 2 → ℝ) :=
  actualS3NativeContactFiberCoordinates α s hs j p

theorem literal_original_beta_on_native_pivot_vectors
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (p : actualS3NativeContactBaseWindow α s hs j) :
    actualS3NativeContactPivotArea α B s hs j ((actualStereo s hs) p) =
      B p ![(actualS3NativeContactPivotBasis α s hs p p.2.1 j p.2.2 0 : ActualS3Tangent p),
        (actualS3NativeContactPivotBasis α s hs p p.2.1 j p.2.2 1 : ActualS3Tangent p)] :=
  (actual_s3_native_contact_pivot_area_is_actual_restricted_form α B s hs j p).trans
    (actual_s3_native_contact_restriction_on_true_slots α B p _ _)

#print axioms literal_subspace_source_product
#print axioms literal_local_mathlib_trivialization_has_same_tangent_derivative
#print axioms literal_local_fiber_linear_coordinates
#print axioms literal_original_beta_on_native_pivot_vectors
end ActualCannasCh11P66NativeContactTrivializationRAW
