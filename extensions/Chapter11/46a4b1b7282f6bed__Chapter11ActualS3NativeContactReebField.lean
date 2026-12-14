import CannasHarness.Chapter11ActualS3ContactReebPivotSolve

/-! The actual native equations follow for each inverse tangent lift
of the literal finite-coordinate solution. The two original sphere
charts cover every base point; true pointwise uniqueness identifies
all their local pivot choices with a single original tangent field. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Ch11OriginalVolumeContraction Ch11OriginalPositiveCoordinate
open Set
open scoped Manifold ContDiff

def actualS3NativeContactReebPivotChart
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (x : X) : X :=
  actualContactReebPivotFormula (actualS3NativeCovectorPullback α s hs x)
    (actualNativeAltStereoPullback B s hs x) j

theorem actual_s3_native_contact_reeb_true_model_wedge_nonzero
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) (s : ℝ) (hs : s^2 = 1) (x : X) :
    actualWedgeOneTwo3 (actualS3NativeCovectorPullback α s hs x)
      (actualNativeAltStereoPullback B s hs x) ≠ 0 := by
  let a := actualStereo s hs
  let p := a.symm x
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hp : p ∈ a.source := a.symm.map_source hx
  have hax : a p = x := a.right_inv hx
  let μ := actualS3NativeWedgeOneTwo α B
  intro hz
  have hC : actualNativeAltStereoPullback μ s hs x = 0 :=
    (actual_s3_native_wedge_one_two_true_chart α B s hs x).trans hz
  apply hμ p
  change μ p = 0
  rw [actual_native_alt_value_is_recovered_from_its_chart_pullback μ s hs p hp]
  unfold actualNativeAltFromStereo
  change (actualNativeAltStereoPullback μ s hs (a p)).compContinuousLinearMap _ = 0
  rw [hax,hC]
  rfl

theorem actual_s3_native_contact_reeb_true_pivots_cover
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) (s : ℝ) (hs : s^2 = 1) (x : X) :
    ∃ j : Fin 3, x ∈ actualS3ContactPivotOpen α s hs j :=
  actual_contact_reeb_pivot_exists_of_model_wedge _ _
    (actual_s3_native_contact_reeb_true_model_wedge_nonzero α B hμ s hs x)

theorem actual_s3_native_contact_reeb_lift_of_each_true_pivot
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) (s : ℝ) (hs : s^2 = 1)
    (p : S3) (hp : p ∈ (actualStereo s hs).source)
    (j : Fin 3) (hj : (actualStereo s hs) p ∈ actualS3ContactPivotOpen α s hs j) :
    let D := actualStereoNativeTangentChart s hs p hp
    let w := actualS3NativeContactReebPivotChart α B s hs j ((actualStereo s hs) p)
    α p (D.symm w) = 1 ∧ D.symm w ∈ actualS3NativeTwoLeftKernel B p := by
  let x := (actualStereo s hs) p
  let D := actualStereoNativeTangentChart s hs p hp
  let L := actualS3NativeCovectorPullback α s hs x
  let C := actualNativeAltStereoPullback B s hs x
  let w := actualS3NativeContactReebPivotChart α B s hs j x
  have hL : L = actualS3NativeCovectorComponent α s hs p hp :=
    actual_s3_native_covector_pullback_at_covered_point α s hs p hp
  have hC : C = actualNativeAltInStereoAtPoint B s hs p hp :=
    actual_native_alt_stereo_pullback_at_covered_point B s hs p hp
  obtain ⟨h1,h2⟩ := actual_contact_reeb_pivot_formula_solves_full_model_equations L C j hj
    (actual_s3_native_contact_reeb_true_model_wedge_nonzero α B hμ s hs x)
  change L w = 1 at h1
  change ∀ v : X, C ![w,v] = 0 at h2
  constructor
  · rw [hL] at h1
    exact h1
  · intro v
    have h := h2 (D v)
    rw [hC] at h
    change B p (fun i => D.symm ((![w,D v] : Fin 2 → X) i)) = 0 at h
    have hu : (fun i => D.symm ((![w,D v] : Fin 2 → X) i)) = ![D.symm w,v] := by
      funext i
      fin_cases i
      · rfl
      · exact D.symm_apply_apply v
    rwa [hu] at h

theorem actual_s3_native_contact_reeb_at_exists
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) (p : S3) :
    ∃ R : ActualS3Tangent p, α p R = 1 ∧ R ∈ actualS3NativeTwoLeftKernel B p := by
  obtain ⟨s,hs,hp⟩ : ∃ (s : ℝ) (hs : s^2 = 1), p ∈ (actualStereo s hs).source := by
    rcases actual_native_alt_chart_pair_covers_sphere p with hN | hS
    · exact ⟨1,actualNorthSign,hN⟩
    · exact ⟨-1,actualSouthSign,hS⟩
  obtain ⟨j,hj⟩ := actual_s3_native_contact_reeb_true_pivots_cover α B hμ s hs ((actualStereo s hs) p)
  exact ⟨_, actual_s3_native_contact_reeb_lift_of_each_true_pivot α B hμ s hs p hp j hj⟩

def actualS3NativeReebFromContactVolume
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) : ActualS3NativeTangentField :=
  fun p => Classical.choose (actual_s3_native_contact_reeb_at_exists α B hμ p)

theorem actual_s3_native_reeb_from_contact_volume_has_original_equations
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) :
    ActualS3NativeReebEquations α B (actualS3NativeReebFromContactVolume α B hμ) :=
  ⟨fun p => (Classical.choose_spec (actual_s3_native_contact_reeb_at_exists α B hμ p)).1,
    fun p => (Classical.choose_spec (actual_s3_native_contact_reeb_at_exists α B hμ p)).2⟩

theorem actual_s3_native_contact_reeb_at_is_unique
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (p : S3) (hμ : actualS3NativeWedgeOneTwo α B p ≠ 0)
    (u v : ActualS3Tangent p)
    (hu : α p u = 1 ∧ u ∈ actualS3NativeTwoLeftKernel B p)
    (hv : α p v = 1 ∧ v ∈ actualS3NativeTwoLeftKernel B p) : u = v := by
  apply actual_s3_native_top_left_slots_separate_tangent_vectors (actualS3NativeWedgeOneTwo α B) p hμ
  intro w
  rw [actual_s3_native_wedge_left_slots_on_two_kernel α B p u hu.2,
    actual_s3_native_wedge_left_slots_on_two_kernel α B p v hv.2,hu.1,hv.1]

theorem actual_s3_native_reeb_from_contact_volume_matches_every_pivot
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) (s : ℝ) (hs : s^2 = 1)
    (j : Fin 3) (x : X) (hj : x ∈ actualS3ContactPivotOpen α s hs j) :
    actualS3NativeVectorInTrueStereo (actualS3NativeReebFromContactVolume α B hμ) s hs x =
      actualS3NativeContactReebPivotChart α B s hs j x := by
  let a := actualStereo s hs
  let p := a.symm x
  have hx : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hp : p ∈ a.source := a.symm.map_source hx
  have hax : a p = x := a.right_inv hx
  let D := actualStereoNativeTangentChart s hs p hp
  let R := actualS3NativeReebFromContactVolume α B hμ
  let W := actualS3NativeContactReebPivotChart α B s hs j
  have hjp : a p ∈ actualS3ContactPivotOpen α s hs j := by rwa [hax]
  have hW := actual_s3_native_contact_reeb_lift_of_each_true_pivot α B hμ s hs p hp j hjp
  change α p (D.symm (W (a p))) = 1 ∧ D.symm (W (a p)) ∈ actualS3NativeTwoLeftKernel B p at hW
  rw [hax] at hW
  have hR := actual_s3_native_reeb_from_contact_volume_has_original_equations α B hμ
  have he : R p = D.symm (W x) :=
    actual_s3_native_contact_reeb_at_is_unique α B p (hμ p) _ _ ⟨hR.1 p,hR.2 p⟩ hW
  change D (R p) = W x
  rw [he,D.apply_symm_apply]

#print axioms actual_s3_native_contact_reeb_true_model_wedge_nonzero
#print axioms actual_s3_native_contact_reeb_true_pivots_cover
#print axioms actual_s3_native_contact_reeb_lift_of_each_true_pivot
#print axioms actual_s3_native_contact_reeb_at_exists
#print axioms actual_s3_native_reeb_from_contact_volume_has_original_equations
#print axioms actual_s3_native_contact_reeb_at_is_unique
#print axioms actual_s3_native_reeb_from_contact_volume_matches_every_pivot

end CannasHarness.Smooth.Ch11ActualS3NativeTangent
