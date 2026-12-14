import CannasHarness.Chapter11ActualS3NativeContactReebSmooth

/-! Independent statement-level audit: the literal original covector,
same signed exterior and actual Mathlib tangent bundle are retained. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Smooth
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3NativeTangent
open Ch11OriginalVolumeContraction Ch11OriginalPositiveCoordinate

local notation "I₃" => 𝓘(ℝ, X)
local instance ch11NativeContactReebRaw_chartedSpace : ChartedSpace X S3 := actualS3TwoChartedSpace
local instance ch11NativeContactReebRaw_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem auditActualS3ContactVolumeProducesTrueSmoothReeb
    (a : NativeCotangentField) (b : ActualNativeAlternatingField 2)
    (ha : ∀ (s : ℝ) (hs : s^2 = 1), ContDiff ℝ ∞ (actualS3NativeCovectorPullback a s hs))
    (hb : ∀ (s : ℝ) (hs : s^2 = 1),
      actualCoordinateExterior (actualS3NativeCovectorPullback a s hs) = actualNativeAltStereoPullback b s hs)
    (hv : ∀ p : S3, actualS3NativeWedgeOneTwo a b p ≠ 0) :
    ∃! r : (p : S3) → ActualS3Tangent p,
      ContMDiff I₃ (ModelWithCorners.prod I₃ I₃) ∞
        (fun p => (⟨p,r p⟩ : TangentBundle I₃ S3)) ∧
      ((∀ p : S3, a p (r p) = 1) ∧ ∀ (p : S3) (v : ActualS3Tangent p), b p ![r p,v] = 0) ∧
      actualS3NativeVolumeContraction (actualS3NativeWedgeOneTwo a b) r = b :=
  actual_s3_native_contact_volume_has_unique_smooth_reeb a b ha hb hv

theorem auditActualS3EveryRealPivotReturnsSameOriginalNativeReeb
    (a : NativeCotangentField) (b : ActualNativeAlternatingField 2)
    (hv : ∀ p : S3, actualS3NativeWedgeOneTwo a b p ≠ 0)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (x : X) :
    let l := actualS3NativeCovectorPullback a s hs x
    let B := actualNativeAltStereoPullback b s hs x
    let T := (l (coordinateBasis3 j))⁻¹ • coordinateBasis3 j
    let E (i : Fin 2) := coordinateBasis3 (j.succAbove i) -
      (l (coordinateBasis3 (j.succAbove i)) / l (coordinateBasis3 j)) • coordinateBasis3 j
    let k := B ![E 0,E 1]
    l (coordinateBasis3 j) ≠ 0 →
    k ≠ 0 ∧
      actualS3NativeVectorInTrueStereo (actualS3NativeReebFromContactVolume a b hv) s hs x =
        T + ((-B ![T,E 1] / k) • E 0 - (-B ![T,E 0] / k) • E 1) := by
  intro l B _ _ _ hj
  change B ![actualContactPivotVector l j 0,actualContactPivotVector l j 1] ≠ 0 ∧ _
  have hμ : actualWedgeOneTwo3 l B ≠ 0 :=
    actual_s3_native_contact_reeb_true_model_wedge_nonzero a b hv s hs x
  exact ⟨actual_contact_reeb_pivot_area_nonzero_of_model_wedge l B j hj hμ,
    actual_s3_native_reeb_from_contact_volume_matches_every_pivot a b hv s hs j x hj⟩

#print axioms auditActualS3ContactVolumeProducesTrueSmoothReeb
#print axioms auditActualS3EveryRealPivotReturnsSameOriginalNativeReeb
