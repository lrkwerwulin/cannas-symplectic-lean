import CannasHarness.Chapter11ActualS3ConformalReebSmoothPivotFormula
import CannasHarness.Chapter11ActualS3NativeConformalReebField

/-! Which exact smooth chart formula? The one for the already accepted
unique horizontal correction. The actual basis area and actual native
df on each pivot vector are identified with the genuine chart values. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8800000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11OriginalVolumeContraction
open Set
open scoped Manifold ContDiff
local notation "I₃" => 𝓘(ℝ, X)
local notation "I₁" => 𝓘(ℝ, ℝ)

local instance ch11ReebPivotAgreement_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11ReebPivotAgreement_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

theorem actual_s3_reeb_pivot_area_equals_original_plane_signed_area
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source)
    (j : Fin 3) (hj : (actualStereo s hs) p ∈ actualS3ContactPivotOpen α s hs j) :
    let b := actualS3NativeContactPivotBasis α s hs p hp j hj
    actualS3ReebPivotSignedAreaChart α B s hs j ((actualStereo s hs) p) =
      actualS3NativeRestrictedContactTwo α B p ![b 0,b 1] := by
  let x := actualStereo s hs p
  let b := actualS3NativeContactPivotBasis α s hs p hp j hj
  let e := actualS3ReebPivotVectorChart α s hs j
  let D := actualStereoNativeTangentChart s hs p hp
  have he (i : Fin 2) : D (b i : ActualS3Tangent p) = e i x :=
    actual_s3_native_contact_pivot_basis_has_literal_true_coordinates α s hs p hp j hj i
  have hD (i : Fin 2) : D.symm (e i x) = (b i : ActualS3Tangent p) := by rw [← he i,D.symm_apply_apply]
  change actualNativeAltStereoPullback B s hs (actualStereo s hs p) ![e 0 x,e 1 x] =
    actualS3NativeRestrictedContactTwo α B p ![b 0,b 1]
  rw [actual_native_alt_stereo_pullback_at_covered_point B s hs p hp,
    actual_s3_native_contact_restriction_on_true_slots]
  change B p (fun i => D.symm (![e 0 x,e 1 x] i)) = B p ![(b 0 : ActualS3Tangent p),(b 1 : ActualS3Tangent p)]
  apply congrArg (fun u : Fin 2 → ActualS3Tangent p => B p u)
  funext i
  fin_cases i
  · exact hD 0
  · exact hD 1

theorem actual_s3_reeb_pivot_numerator_equals_original_horizontal_target
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f) (α : NativeCotangentField)
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source)
    (j : Fin 3) (hj : (actualStereo s hs) p ∈ actualS3ContactPivotOpen α s hs j)
    (i : Fin 2) :
    let b := actualS3NativeContactPivotBasis α s hs p hp j hj
    actualS3ReebPivotNumeratorChart f α s hs j i ((actualStereo s hs) p) =
      actualS3NativeConformalHorizontalTarget f α p (b i) := by
  let a := actualStereo s hs
  let x := a p
  let A := actualS3NativeCovectorPullback α s hs
  let b := actualS3NativeContactPivotBasis α s hs p hp j hj
  let F := actualS3ContactScaleChartFunction f s hs
  let e := actualS3ReebPivotVectorChart α s hs j i x
  let q := coordinateBasis3 j
  let D := actualStereoNativeTangentChart s hs p hp
  let d := actualS3ContactScaleTangentCovector f p
  have he : D (b i : ActualS3Tangent p) = e :=
    actual_s3_native_contact_pivot_basis_has_literal_true_coordinates α s hs p hp j hj i
  have hD : D.symm e = (b i : ActualS3Tangent p) := by rw [← he,D.symm_apply_apply]
  have hAq : A x q = α p (D.symm q) := by
    change actualS3NativeCovectorPullback α s hs (a p) q = _
    rw [actual_s3_native_covector_pullback_at_covered_point α s hs p hp]
    rfl
  have hA0 : A x e = 0 := actual_contact_pivot_vector_lies_in_kernel (A x) j hj i
  have hA0' : α p (b i : ActualS3Tangent p) = 0 := (b i).2
  have hQ : A x q ≠ 0 := hj
  have hw := actual_s3_native_contact_scale_wedge_has_literal_signed_chart f hf α s hs (a p)
  rw [actual_native_alt_stereo_pullback_at_covered_point
    (actualS3NativeContactScaleWedgeCorrection f α) s hs p hp] at hw
  have h := congrArg (fun K : AltTwo => K ![e,q]) hw
  change actualTopologicalSignedWedgeOneOne d (α p) (fun k => D.symm (![e,q] k)) =
    actualTopologicalSignedWedgeOneOne (fderiv ℝ F x) (A x) ![e,q] at h
  rw [actual_topological_signed_one_one_slots,actual_topological_signed_one_one_slots] at h
  change d (D.symm e) * α p (D.symm q) - d (D.symm q) * α p (D.symm e) =
    fderiv ℝ F x e * A x q - fderiv ℝ F x q * A x e at h
  rw [hD,← hAq,hA0,hA0',mul_zero,mul_zero,sub_zero,sub_zero] at h
  have hd : d (b i : ActualS3Tangent p) = fderiv ℝ F x e := mul_right_cancel₀ hQ h
  have hF : F x = f p := congrArg f (a.left_inv hp)
  change ((F x)^2)⁻¹ * fderiv ℝ F x e = ((f p)^2)⁻¹ * d (b i : ActualS3Tangent p)
  rw [hF,hd]

theorem actual_s3_reeb_pivot_area_really_nonzero_on_each_true_patch
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2) (R : ActualS3NativeTangentField)
    (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (x : X) (hx : x ∈ actualS3ContactPivotOpen α s hs j) :
    actualS3ReebPivotSignedAreaChart α B s hs j x ≠ 0 := by
  let a := actualStereo s hs
  let p := a.symm x
  have ht : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hp : p ∈ a.source := a.symm.map_source ht
  have hax : a p = x := a.right_inv ht
  have hj : a p ∈ actualS3ContactPivotOpen α s hs j := hax.symm ▸ hx
  let b := actualS3NativeContactPivotBasis α s hs p hp j hj
  let A := actualS3NativeRestrictedContactTwo α B p
  have hr := actual_s3_native_contact_restriction_has_trivial_left_radical α B R p (hμ p) (hR.1 p) (hR.2 p)
  have hArea : A ![b 0,b 1] ≠ 0 := actual_reeb_nondegenerate_plane_has_nonzero_true_basis_area b A hr
  rw [← hax,actual_s3_reeb_pivot_area_equals_original_plane_signed_area α B s hs p hp j hj]
  exact hArea

def actualS3NativeConformalReebAmbientCorrection
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) : ActualS3NativeTangentField :=
  fun p => (actualS3NativeConformalReebHorizontalCorrection f α B R hR hμ p : ActualS3Tangent p)

theorem actual_s3_native_horizontal_correction_matches_literal_smooth_pivot_formula
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2) (R : ActualS3NativeTangentField)
    (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (s : ℝ) (hs : s^2 = 1) (j : Fin 3) (x : X) (hx : x ∈ actualS3ContactPivotOpen α s hs j) :
    actualS3NativeVectorInTrueStereo (actualS3NativeConformalReebAmbientCorrection f α B R hR hμ) s hs x =
      actualS3ReebHorizontalFormulaChart f α B s hs j x := by
  let a := actualStereo s hs
  let p := a.symm x
  have ht : x ∈ a.target := by simp only [a,actual_stereo_target,mem_univ]
  have hp : p ∈ a.source := a.symm.map_source ht
  have hax : a p = x := a.right_inv ht
  have hj : a p ∈ actualS3ContactPivotOpen α s hs j := hax.symm ▸ hx
  let b := actualS3NativeContactPivotBasis α s hs p hp j hj
  let Ω := actualS3NativeRestrictedContactTwo α B p
  let d := actualS3NativeConformalHorizontalTarget f α p
  let L := actualS3ReebPivotNumeratorChart f α s hs j
  let K := actualS3ReebPivotSignedAreaChart α B s hs j
  let e := actualS3ReebPivotVectorChart α s hs j
  let D := actualStereoNativeTangentChart s hs p hp
  have hE (i : Fin 2) : D (b i : ActualS3Tangent p) = e i (a p) :=
    actual_s3_native_contact_pivot_basis_has_literal_true_coordinates α s hs p hp j hj i
  have hK : K (a p) = Ω ![b 0,b 1] :=
    actual_s3_reeb_pivot_area_equals_original_plane_signed_area α B s hs p hp j hj
  have hL (i : Fin 2) : L i (a p) = d (b i) :=
    actual_s3_reeb_pivot_numerator_equals_original_horizontal_target f hf α s hs p hp j hj i
  have hEx (i : Fin 2) : D (b i : ActualS3Tangent p) = e i x :=
    (hE i).trans (congrArg (e i) hax)
  have hKx : K x = Ω ![b 0,b 1] := (congrArg K hax).symm.trans hK
  have hLx (i : Fin 2) : L i x = d (b i) := (congrArg (L i) hax).symm.trans (hL i)
  change D (actualS3NativeConformalReebHorizontalCorrection f α B R hR hμ p : ActualS3Tangent p) =
    (L 1 x / K x) • e 0 x - (L 0 x / K x) • e 1 x
  rw [actual_s3_native_conformal_horizontal_agrees_with_each_true_pivot_formula f α B R hR hμ s hs p hp j hj]
  change D ((d (b 1)/Ω ![b 0,b 1]) • (b 0 : ActualS3Tangent p) -
      (d (b 0)/Ω ![b 0,b 1]) • (b 1 : ActualS3Tangent p)) =
    (L 1 x / K x) • e 0 x - (L 0 x / K x) • e 1 x
  rw [map_sub,map_smul,map_smul,hEx 0,hEx 1,← hLx 0,← hLx 1,← hKx]

#print axioms actual_s3_reeb_pivot_area_equals_original_plane_signed_area
#print axioms actual_s3_reeb_pivot_numerator_equals_original_horizontal_target
#print axioms actual_s3_reeb_pivot_area_really_nonzero_on_each_true_patch
#print axioms actual_s3_native_horizontal_correction_matches_literal_smooth_pivot_formula
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
