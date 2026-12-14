import CannasHarness.Chapter11ActualS3NativeConformalReebPointwise

/-! The pointwise native Reeb field after rescaling the original form,
including uniqueness and an exact test for when its value is only an
inverse multiple of the old vector. No smooth-section or flow result. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8300000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open scoped ContDiff Manifold
local notation "I₃" => 𝓘(ℝ, X)
local notation "I₁" => 𝓘(ℝ, ℝ)

local instance ch11ConformalReebField_chartedSpace : ChartedSpace X S3 :=
  actualS3TwoChartedSpace
local instance ch11ConformalReebField_isManifold : IsManifold I₃ ∞ S3 :=
  actual_standard_s3_is_manifold_two_stereographic

def actualS3NativeConformalReebHorizontalCorrection
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) :
    ∀ p, actualS3NativeContactPlane α p :=
  fun p => Classical.choose (actual_s3_native_contact_plane_has_unique_horizontal_solution α B R hR p
    (hμ p) (actualS3NativeConformalHorizontalTarget f α p))

theorem actual_s3_native_conformal_horizontal_correction_has_true_pairing
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (p : S3) (v : actualS3NativeContactPlane α p) :
    actualS3NativeRestrictedContactTwo α B p
      ![actualS3NativeConformalReebHorizontalCorrection f α B R hR hμ p,v] =
        actualS3NativeConformalHorizontalTarget f α p v :=
  (Classical.choose_spec (actual_s3_native_contact_plane_has_unique_horizontal_solution α B R hR p
    (hμ p) (actualS3NativeConformalHorizontalTarget f α p))).1 v

theorem actual_s3_native_conformal_horizontal_agrees_with_each_true_pivot_formula
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (s : ℝ) (hs : s^2 = 1) (p : S3) (hp : p ∈ (actualStereo s hs).source)
    (j : Fin 3) (hj : (actualStereo s hs) p ∈ actualS3ContactPivotOpen α s hs j) :
    let b := actualS3NativeContactPivotBasis α s hs p hp j hj
    let A := actualS3NativeRestrictedContactTwo α B p
    let l := actualS3NativeConformalHorizontalTarget f α p
    actualS3NativeConformalReebHorizontalCorrection f α B R hR hμ p =
      (l (b 1) / A ![b 0,b 1]) • b 0 - (l (b 0) / A ![b 0,b 1]) • b 1 := by
  let b := actualS3NativeContactPivotBasis α s hs p hp j hj
  let A := actualS3NativeRestrictedContactTwo α B p
  let l := actualS3NativeConformalHorizontalTarget f α p
  have hRad := actual_s3_native_contact_restriction_has_trivial_left_radical α B R p (hμ p) (hR.1 p) (hR.2 p)
  have hb := actual_reeb_nondegenerate_plane_has_nonzero_true_basis_area b A hRad
  let W := actualReebHorizontalBasisSolve b A l
  have hW := actual_reeb_horizontal_basis_solve_literal_equation b A l hb
  have hU := (Classical.choose_spec (actual_s3_native_contact_plane_has_unique_horizontal_solution α B R hR p
    (hμ p) l)).2
  exact (hU W hW).symm

def actualS3NativeConformalReebFieldValue
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) : ActualS3NativeTangentField :=
  fun p => actualS3NativeConformalReebPoint f α R p
    (actualS3NativeConformalReebHorizontalCorrection f α B R hR hμ p)

theorem actual_s3_native_conformal_reeb_field_has_true_exterior_equations_and_is_unique
    (f : S3 → ℝ) (hf : ContMDiff I₃ I₁ ∞ f) (hnf : ∀ p, f p ≠ 0)
    (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (hα : ActualS3NativeCovectorSmoothInTrueCharts α) (hB : ActualS3NativeCovectorHasTrueExterior α B)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0) :
    let β := actualS3ContactScaledCovector f α
    let C := actualS3NativeContactRescaledExterior f α B
    let S := actualS3NativeConformalReebFieldValue f α B R hR hμ
    ActualS3NativeCovectorHasTrueExterior β C ∧
      ActualS3NativeReebEquations β C S ∧
      ∀ V : ActualS3NativeTangentField, ActualS3NativeReebEquations β C V → V = S := by
  let β := actualS3ContactScaledCovector f α
  let C := actualS3NativeContactRescaledExterior f α B
  let S := actualS3NativeConformalReebFieldValue f α B R hR hμ
  have hP (p : S3) : β p (S p) = 1 ∧ S p ∈ actualS3NativeTwoLeftKernel C p :=
    actual_s3_native_conformal_reeb_point_has_normalization_and_full_kernel f α B R hR p (hnf p)
      (actualS3NativeConformalReebHorizontalCorrection f α B R hR hμ p)
      (actual_s3_native_conformal_horizontal_correction_has_true_pairing f α B R hR hμ p)
  have hS : ActualS3NativeReebEquations β C S := ⟨fun p => (hP p).1,fun p => (hP p).2⟩
  have hμC (p : S3) : actualS3NativeWedgeOneTwo β C p ≠ 0 :=
    (actual_s3_native_contact_nonzero_volume_and_orientation_survive_rescaling f α B p (hnf p)).2.mpr (hμ p)
  exact ⟨actual_s3_native_contact_rescaled_exterior_is_literal_chart_exterior f hf α B hα hB,
    hS,fun _ hV => actual_s3_native_reeb_solution_is_unique_for_same_nonzero_wedge hμC hV hS⟩

theorem actual_s3_native_conformal_reeb_point_is_only_inverse_multiple_iff_df_vanishes_on_xi
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (hμ : ∀ p, actualS3NativeWedgeOneTwo α B p ≠ 0)
    (p : S3) (hnf : f p ≠ 0) :
    actualS3NativeConformalReebFieldValue f α B R hR hμ p = (f p)⁻¹ • R p ↔
      ∀ v : actualS3NativeContactPlane α p,
        actualS3ContactScaleTangentCovector f p (v : ActualS3Tangent p) = 0 := by
  let Z := actualS3NativeConformalReebHorizontalCorrection f α B R hR hμ p
  let u := (f p)⁻¹ • R p
  have hZ : Z = 0 ↔ ∀ v : actualS3NativeContactPlane α p,
      actualS3ContactScaleTangentCovector f p (v : ActualS3Tangent p) = 0 :=
    actual_s3_native_conformal_reeb_correction_zero_iff_horizontal_df_zero f α B R hR p (hμ p) hnf Z
      (actual_s3_native_conformal_horizontal_correction_has_true_pairing f α B R hR hμ p)
  change u + (Z : ActualS3Tangent p) = u ↔ _
  rw [← hZ]
  constructor
  · intro h
    apply Subtype.ext
    exact add_left_cancel (h.trans (add_zero u).symm)
  · intro h
    rw [h]
    exact add_zero u

#print axioms actualS3NativeConformalReebHorizontalCorrection
#print axioms actual_s3_native_conformal_horizontal_correction_has_true_pairing
#print axioms actual_s3_native_conformal_horizontal_agrees_with_each_true_pivot_formula
#print axioms actual_s3_native_conformal_reeb_field_has_true_exterior_equations_and_is_unique
#print axioms actual_s3_native_conformal_reeb_point_is_only_inverse_multiple_iff_df_vanishes_on_xi
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
