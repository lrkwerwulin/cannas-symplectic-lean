import CannasHarness.Chapter11ActualS3ContactPlaneCoordinatePivot
import CannasHarness.Chapter11ActualS3NativeContactPlaneSplit

/-! The explicit pivot vectors lift to an actual basis of the native
contact plane, using the genuine tangent chart and the same covector.
The restriction of the same two-form has trivial left radical, using
the verified Reeb line and the actual complementary projection. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6100000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalVolumeContraction
open scoped Manifold ContDiff

local instance ch11NativeContactPlaneFrames_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeContactPlaneFrames_isManifold : IsManifold (𝓘(ℝ, X)) ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def actualS3NativeContactPlaneTrueChartEquiv
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (p : S3)
    (hp : p ∈ (actualStereo s hs).source) :
    actualS3NativeContactPlane α p ≃ₗ[ℝ]
      (actualS3NativeCovectorPullback α s hs ((actualStereo s hs) p)).toLinearMap.ker := by
  let l := actualS3NativeCovectorPullback α s hs ((actualStereo s hs) p)
  let D := actualStereoNativeTangentChart s hs p hp
  have hl : l = actualS3NativeCovectorComponent α s hs p hp :=
    actual_s3_native_covector_pullback_at_covered_point α s hs p hp
  have hinv (v : X) : α p (D.symm v) = l v := by
    rw [hl]
    rfl
  have hfor (v : ActualS3Tangent p) : l (D v) = α p v := by
    rw [← hinv,ContinuousLinearEquiv.symm_apply_apply]
  exact
    { toFun := fun v => ⟨D v, (hfor v).trans v.2⟩
      invFun := fun v => ⟨D.symm v, (hinv v).trans v.2⟩
      left_inv := fun v => Subtype.ext (D.symm_apply_apply (v : ActualS3Tangent p))
      right_inv := fun v => Subtype.ext (D.apply_symm_apply (v : X))
      map_add' := fun u v => Subtype.ext (map_add D (u : ActualS3Tangent p) (v : ActualS3Tangent p))
      map_smul' := fun c v => Subtype.ext (map_smul D c (v : ActualS3Tangent p)) }

def actualS3NativeContactPivotBasis
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (p : S3)
    (hp : p ∈ (actualStereo s hs).source) (j : Fin 3)
    (hj : (actualStereo s hs) p ∈ actualS3ContactPivotOpen α s hs j) :
    Module.Basis (Fin 2) ℝ (actualS3NativeContactPlane α p) :=
  (actualContactPivotBasis (actualS3NativeCovectorPullback α s hs ((actualStereo s hs) p)) j hj).map
    (actualS3NativeContactPlaneTrueChartEquiv α s hs p hp).symm

theorem actual_s3_native_contact_pivot_basis_has_literal_true_coordinates
    (α : NativeCotangentField) (s : ℝ) (hs : s^2 = 1) (p : S3)
    (hp : p ∈ (actualStereo s hs).source) (j : Fin 3)
    (hj : (actualStereo s hs) p ∈ actualS3ContactPivotOpen α s hs j) (i : Fin 2) :
    actualStereoNativeTangentChart s hs p hp
      (actualS3NativeContactPivotBasis α s hs p hp j hj i : ActualS3Tangent p) =
      actualContactPivotVector (actualS3NativeCovectorPullback α s hs ((actualStereo s hs) p)) j i := by
  rw [actualS3NativeContactPivotBasis,Module.Basis.map_apply]
  let D := actualStereoNativeTangentChart s hs p hp
  let l := actualS3NativeCovectorPullback α s hs ((actualStereo s hs) p)
  change D (D.symm (actualContactPivotBasis l j hj i : X)) = actualContactPivotVector l j i
  rw [D.apply_symm_apply,actual_contact_pivot_basis_is_literal_vector]

theorem actual_s3_native_two_form_swaps_two_true_slots
    (B : ActualNativeAlternatingField 2) (p : S3) (u v : ActualS3Tangent p) :
    B p ![v,u] = -B p ![u,v] := by
  let w : Fin 2 → ActualS3Tangent p := ![u,v]
  have hx : w ∘ Equiv.swap (0 : Fin 2) 1 = ![v,u] := by
    funext i
    fin_cases i <;> rfl
  have h := (B p).toAlternatingMap.map_swap w (show (0 : Fin 2) ≠ 1 by decide)
  rw [hx] at h
  exact h

def actualS3NativeRestrictedContactTwo (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (p : S3) : actualS3NativeContactPlane α p [⋀^Fin 2]→L[ℝ] ℝ :=
  (B p).compContinuousLinearMap (actualS3NativeContactPlane α p).subtypeL

theorem actual_s3_native_contact_restriction_on_true_slots
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2) (p : S3)
    (v w : actualS3NativeContactPlane α p) :
    actualS3NativeRestrictedContactTwo α B p ![v,w] =
      B p ![(v : ActualS3Tangent p),(w : ActualS3Tangent p)] := by
  change B p (fun i => ((![v,w] : Fin 2 → actualS3NativeContactPlane α p) i : ActualS3Tangent p)) = _
  apply congrArg (fun z : Fin 2 → ActualS3Tangent p => B p z)
  funext i
  fin_cases i <;> rfl

theorem actual_s3_native_contact_restriction_has_trivial_left_radical
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (p : S3)
    (hμ : actualS3NativeWedgeOneTwo α B p ≠ 0)
    (hR : α p (R p) = 1) (hB : R p ∈ actualS3NativeTwoLeftKernel B p)
    (v : actualS3NativeContactPlane α p)
    (hv : ∀ w : actualS3NativeContactPlane α p, actualS3NativeRestrictedContactTwo α B p ![v,w] = 0) :
    v = 0 := by
  have htest (u : ActualS3Tangent p) : B p ![(v : ActualS3Tangent p),u] = 0 := by
    let k := actualS3NativeContactProjection α R p u
    have hk : k ∈ actualS3NativeContactPlane α p :=
      actual_s3_native_contact_projection_mem_plane α R p hR u
    have hvk : B p ![(v : ActualS3Tangent p),k] = 0 := by
      simpa only [actual_s3_native_contact_restriction_on_true_slots] using hv ⟨k,hk⟩
    have hkv : B p ![k,(v : ActualS3Tangent p)] = 0 := by
      rw [actual_s3_native_two_form_swaps_two_true_slots B p (v : ActualS3Tangent p) k,hvk,neg_zero]
    have hRv : B p ![R p,(v : ActualS3Tangent p)] = 0 := hB (v : ActualS3Tangent p)
    have hd : k + (α p u) • R p = u := sub_add_cancel _ _
    have huv : B p ![u,(v : ActualS3Tangent p)] = 0 := by
      rw [← hd]
      rw [ContinuousAlternatingMap.vecCons_add,ContinuousAlternatingMap.vecCons_smul]
      change B p ![k,(v : ActualS3Tangent p)] +
        (α p u) • B p ![R p,(v : ActualS3Tangent p)] = 0
      rw [hkv,hRv,smul_zero,add_zero]
    rw [actual_s3_native_two_form_swaps_two_true_slots B p u (v : ActualS3Tangent p),huv,neg_zero]
  have hker : (v : ActualS3Tangent p) ∈ actualS3NativeTwoLeftKernel B p := htest
  rw [actual_s3_native_two_left_kernel_eq_reeb_line α B R p hμ hR hB] at hker
  apply Subtype.ext
  exact Submodule.disjoint_def.mp (actual_s3_native_contact_plane_is_complement_to_reeb_line α R p hR).disjoint
    (v : ActualS3Tangent p) v.2 hker

theorem actual_s3_native_positive_primitive_has_local_two_frame_nondegenerate_restriction
    (α : NativeCotangentField) (γ : ActualNativeAlternatingField 3) (V : ActualS3NativeTangentField)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hγ : ActualS3NativeVolumeSmoothInTrueCharts γ)
    (hV : ActualS3NativeVectorSmoothInTrueCharts V)
    (hEq : ActualS3NativeCovectorHasTrueExterior α (actualS3NativeVolumeContraction γ V))
    (hVol : ∀ q, γ q ≠ 0) (hPos : ∀ q, 0 < α q (V q))
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source) :
    (∃ j : Fin 3, ∃ hj : (actualStereo s hs) p ∈ actualS3ContactPivotOpen α s hs j,
      (∀ i : Fin 2,
        actualStereoNativeTangentChart s hs p hp
          (actualS3NativeContactPivotBasis α s hs p hp j hj i : ActualS3Tangent p) =
            actualContactPivotVector (actualS3NativeCovectorPullback α s hs ((actualStereo s hs) p)) j i) ∧
      ∀ i : Fin 2, ContDiffOn ℝ ∞ (fun x => actualContactPivotVector
          (actualS3NativeCovectorPullback α s hs x) j i) (actualS3ContactPivotOpen α s hs j)) ∧
    ∀ v : actualS3NativeContactPlane α p,
      (∀ w : actualS3NativeContactPlane α p,
        actualS3NativeRestrictedContactTwo α (actualS3NativeVolumeContraction γ V) p ![v,w] = 0) →
      v = 0 := by
  let R := actualS3NativeNormalizedPositiveField α V
  let B := actualS3NativeVolumeContraction γ V
  obtain ⟨_,hR1,hRB,_,hμ,_,_⟩ :=
    actual_s3_native_positive_primitive_gives_same_normalized_reeb_and_contact_volume α γ V
      hα hγ hV hEq hVol hPos
  obtain ⟨j,hj⟩ := actual_s3_contact_pivots_cover_for_unit_field α R hR1 s hs ((actualStereo s hs) p)
  exact ⟨⟨j,hj,actual_s3_native_contact_pivot_basis_has_literal_true_coordinates α s hs p hp j hj,
      actual_s3_contact_pivot_coordinate_field_smooth hα s hs j⟩,
    actual_s3_native_contact_restriction_has_trivial_left_radical α B R p (hμ p) (hR1 p) (hRB p)⟩

#print axioms actual_s3_native_contact_pivot_basis_has_literal_true_coordinates
#print axioms actual_s3_native_two_form_swaps_two_true_slots
#print axioms actual_s3_native_contact_restriction_on_true_slots
#print axioms actual_s3_native_contact_restriction_has_trivial_left_radical
#print axioms actual_s3_native_positive_primitive_has_local_two_frame_nondegenerate_restriction
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
