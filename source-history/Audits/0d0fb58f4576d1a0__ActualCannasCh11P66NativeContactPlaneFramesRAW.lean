import CannasHarness.Chapter11ActualS3NativeContactFrameTransition

set_option autoImplicit false
set_option warningAsError true

noncomputable section
namespace ActualCannasCh11P66NativeContactPlaneFramesRAW
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
open CannasHarness.Smooth.Ch11OriginalVolumeContraction
open scoped Manifold ContDiff

local instance ch11NativeContactPlaneFramesRAW_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeContactPlaneFramesRAW_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic
local notation "I₃" => 𝓘(ℝ, X)

theorem actual_native_s3_positive_contact_plane_has_literal_local_two_basis_and_nondegenerate_form
    (α : ∀ p : S3, (TangentSpace I₃ p) →L[ℝ] (Bundle.Trivial S3 ℝ) p)
    (γ : ∀ p : S3, (TangentSpace I₃ p) [⋀^Fin 3]→L[ℝ] ℝ)
    (V : ∀ p : S3, TangentSpace I₃ p)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α)
    (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hEq : ActualS3NativeCovectorHasTrueExterior α (actualS3NativeVolumeContraction γ V))
    (hVol : ∀ q, γ q ≠ 0) (hPos : ∀ q, 0 < α q (V q))
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    let x := (actualStereo s hs) p
    let l := actualS3NativeCovectorPullback α s hs x
    (∃ j : Fin 3, l (coordinateBasis3 j) ≠ 0 ∧
      ∃ Q : Module.Basis (Fin 2) ℝ (α p).toLinearMap.ker,
        ∀ i, actualStereoNativeTangentChart s hs p hp (Q i : TangentSpace I₃ p) =
          coordinateBasis3 (j.succAbove i) -
          (l (coordinateBasis3 (j.succAbove i)) / l (coordinateBasis3 j)) • coordinateBasis3 j) ∧
    ∀ v : (α p).toLinearMap.ker,
      (∀ w : (α p).toLinearMap.ker,
        actualS3NativeVolumeContraction γ V p ![(v : TangentSpace I₃ p),(w : TangentSpace I₃ p)] = 0) →
      v = 0 := by
  obtain ⟨⟨j,hj,hQ,_⟩,hB⟩ := actual_s3_native_positive_primitive_has_local_two_frame_nondegenerate_restriction
    α γ V hα hγ hV hEq hVol hPos s hs p hp
  refine ⟨⟨j,hj,actualS3NativeContactPivotBasis α s hs p hp j hj,hQ⟩,?_⟩
  intro v hv
  apply hB v
  intro w
  rw [actual_s3_native_contact_restriction_on_true_slots]
  exact hv w

theorem actual_native_contact_frame_transition_is_actual_switch_derivative_on_literal_basis
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (ht : (-s)^2 = 1) (p : S3)
    (hp : p ∈ (actualStereo s hs).source) (hq : p ∈ (actualStereo (-s) ht).source)
    (j k : Fin 3) (i l : Fin 2)
    (hj : (actualStereo s hs) p ∈ actualS3ContactPivotOpen α s hs j)
    (hk : (actualStereo (-s) ht) p ∈ actualS3ContactPivotOpen α (-s) ht k) :
    let x := (actualStereo s hs) p
    let A := actualS3NativeCovectorPullback α s hs x
    (actualContactPivotEquiv (actualS3NativeCovectorPullback α (-s) ht ((actualStereo (-s) ht) p)) k hk).symm
      ((actualS3NativeContactPlaneTrueChartEquiv α (-s) ht p hq)
        (actualS3NativeContactPivotBasis α s hs p hp j hj i)) l =
      fderiv ℝ (actualStereoSwitch s hs ht : X → X) x
        (coordinateBasis3 (j.succAbove i) -
          (A (coordinateBasis3 (j.succAbove i)) / A (coordinateBasis3 j)) • coordinateBasis3 j)
        (k.succAbove l) :=
  actual_s3_native_contact_transition_entry_is_true_pivot_change α s hs ht p hp hq j k hj hk i l

#print axioms actual_native_s3_positive_contact_plane_has_literal_local_two_basis_and_nondegenerate_form
#print axioms actual_native_contact_frame_transition_is_actual_switch_derivative_on_literal_basis
end ActualCannasCh11P66NativeContactPlaneFramesRAW
