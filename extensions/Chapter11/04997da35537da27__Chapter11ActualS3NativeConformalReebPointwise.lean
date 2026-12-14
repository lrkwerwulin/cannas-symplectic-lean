import CannasHarness.Chapter11ActualReebHorizontalTwoPlaneSolver
import CannasHarness.Chapter11ActualS3NativeContactRescalingExterior

/-! Actual pointwise conformal Reeb formula on the original S³ native
tangent carrier. The contact-plane correction must generally be added.
The full kernel equation follows from the genuine contact-plane split,
not from testing only a pair of frame vectors or only the plane. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8600000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates
open Set
open scoped Manifold

def actualS3NativeConformalHorizontalTarget
    (f : S3 → ℝ) (α : NativeCotangentField) (p : S3) :
    actualS3NativeContactPlane α p →L[ℝ] ℝ :=
  ((f p)^2)⁻¹ • (actualS3ContactScaleTangentCovector f p).comp
    (actualS3NativeContactPlane α p).subtypeL

def actualS3NativeConformalReebPoint
    (f : S3 → ℝ) (α : NativeCotangentField) (R : ActualS3NativeTangentField)
    (p : S3) (Z : actualS3NativeContactPlane α p) : ActualS3Tangent p :=
  (f p)⁻¹ • R p + (Z : ActualS3Tangent p)

theorem actual_s3_native_conformal_reeb_point_has_normalization_and_full_kernel
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (p : S3) (hnf : f p ≠ 0) (Z : actualS3NativeContactPlane α p)
    (hZ : ∀ v : actualS3NativeContactPlane α p,
      actualS3NativeRestrictedContactTwo α B p ![Z,v] = actualS3NativeConformalHorizontalTarget f α p v) :
    let Y := actualS3NativeConformalReebPoint f α R p Z
    actualS3ContactScaledCovector f α p Y = 1 ∧
      Y ∈ actualS3NativeTwoLeftKernel (actualS3NativeContactRescaledExterior f α B) p := by
  let Y := actualS3NativeConformalReebPoint f α R p Z
  let β := actualS3ContactScaledCovector f α
  let C := actualS3NativeContactRescaledExterior f α B
  let d := actualS3ContactScaleTangentCovector f p
  let c := f p
  have hc : c ≠ 0 := hnf
  have hZ0 : α p (Z : ActualS3Tangent p) = 0 := Z.2
  have hY : α p Y = c⁻¹ := by
    change α p (c⁻¹ • R p + (Z : ActualS3Tangent p)) = c⁻¹
    rw [map_add,map_smul,hZ0,hR.1 p,smul_eq_mul,mul_one,add_zero]
  have hN : β p Y = 1 := by
    change c * α p Y = 1
    rw [hY,mul_inv_cancel₀ hc]
  have hInv : c * (c^2)⁻¹ = c⁻¹ := by
    rw [pow_two,mul_inv_rev,← mul_assoc,mul_inv_cancel₀ hc,one_mul]
  have hh (v : actualS3NativeContactPlane α p) : C p ![Y,(v : ActualS3Tangent p)] = 0 := by
    have hz := hZ v
    rw [actual_s3_native_contact_restriction_on_true_slots] at hz
    change B p ![(Z : ActualS3Tangent p),(v : ActualS3Tangent p)] =
      (c^2)⁻¹ * d (v : ActualS3Tangent p) at hz
    have hbR : B p ![R p,(v : ActualS3Tangent p)] = 0 := hR.2 p (v : ActualS3Tangent p)
    have hb : B p ![Y,(v : ActualS3Tangent p)] = (c^2)⁻¹ * d (v : ActualS3Tangent p) := by
      rw [← actual_reeb_alternating_first_linear_true_slots]
      change actualReebAlternatingFirstLinear (B p) (v : ActualS3Tangent p)
        (c⁻¹ • R p + (Z : ActualS3Tangent p)) = _
      rw [map_add,map_smul,actual_reeb_alternating_first_linear_true_slots,
        actual_reeb_alternating_first_linear_true_slots,hbR,smul_zero,zero_add,hz]
    have hv0 : α p (v : ActualS3Tangent p) = 0 := v.2
    change c * B p ![Y,(v : ActualS3Tangent p)] +
      actualTopologicalSignedWedgeOneOne d (α p) ![Y,(v : ActualS3Tangent p)] = 0
    rw [hb,actual_topological_signed_one_one_slots]
    change c * ((c^2)⁻¹ * d (v : ActualS3Tangent p)) +
      (d Y * α p (v : ActualS3Tangent p) - d (v : ActualS3Tangent p) * α p Y) = 0
    rw [hv0,hY,mul_zero,zero_sub,← mul_assoc,hInv]
    ring
  refine ⟨hN,?_⟩
  intro v
  let w := v - (β p v) • Y
  have hw : w ∈ actualS3NativeContactPlane β p := by
    change β p (v - (β p v) • Y) = 0
    rw [map_sub,map_smul,hN,smul_eq_mul,mul_one,sub_self]
  have hSame : actualS3NativeContactPlane β p = actualS3NativeContactPlane α p :=
    actual_s3_native_contact_rescaled_plane_is_same_if_nonzero f α p hc
  have hw' : w ∈ actualS3NativeContactPlane α p := hSame ▸ hw
  have hw0 : C p ![Y,w] = 0 := hh ⟨w,hw'⟩
  have hSplit : w + (β p v) • Y = v := sub_add_cancel _ _
  change C p ![Y,v] = 0
  rw [← hSplit,← actual_reeb_alternating_second_linear_true_slots,map_add,map_smul,
    actual_reeb_alternating_second_linear_true_slots,actual_reeb_alternating_second_linear_true_slots,
    hw0,actual_reeb_alternating_diagonal_zero,smul_zero,add_zero]

theorem actual_s3_native_conformal_reeb_pointwise_iff_unique_horizontal_formula
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (p : S3) (hμ : actualS3NativeWedgeOneTwo α B p ≠ 0) (hnf : f p ≠ 0)
    (Y : ActualS3Tangent p) :
    let β := actualS3ContactScaledCovector f α
    let C := actualS3NativeContactRescaledExterior f α B
    (β p Y = 1 ∧ Y ∈ actualS3NativeTwoLeftKernel C p) ↔
      ∃! Z : actualS3NativeContactPlane α p,
        (∀ v : actualS3NativeContactPlane α p,
          actualS3NativeRestrictedContactTwo α B p ![Z,v] = actualS3NativeConformalHorizontalTarget f α p v) ∧
        Y = actualS3NativeConformalReebPoint f α R p Z := by
  let β := actualS3ContactScaledCovector f α
  let C := actualS3NativeContactRescaledExterior f α B
  change (β p Y = 1 ∧ Y ∈ actualS3NativeTwoLeftKernel C p) ↔ _
  constructor
  · intro hY
    obtain ⟨Z,hZ,hU⟩ := actual_s3_native_contact_plane_has_unique_horizontal_solution α B R hR p hμ
      (actualS3NativeConformalHorizontalTarget f α p)
    let S := actualS3NativeConformalReebPoint f α R p Z
    have hS := actual_s3_native_conformal_reeb_point_has_normalization_and_full_kernel f α B R hR p hnf Z hZ
    have hm : actualS3NativeWedgeOneTwo β C p ≠ 0 :=
      (actual_s3_native_contact_nonzero_volume_and_orientation_survive_rescaling f α B p hnf).2.mpr hμ
    have he : Y = S := by
      apply actual_s3_native_top_left_slots_separate_tangent_vectors (actualS3NativeWedgeOneTwo β C) p hm
      intro w
      have hS' : β p S = 1 ∧ S ∈ actualS3NativeTwoLeftKernel C p := hS
      rw [actual_s3_native_wedge_left_slots_on_two_kernel β C p Y hY.2,
        actual_s3_native_wedge_left_slots_on_two_kernel β C p S hS'.2,hY.1,hS'.1]
    exact ⟨Z,⟨hZ,he⟩,fun W hW => hU W hW.1⟩
  · rintro ⟨Z,⟨hZ,he⟩,_⟩
    rw [he]
    exact actual_s3_native_conformal_reeb_point_has_normalization_and_full_kernel f α B R hR p hnf Z hZ

theorem actual_s3_native_conformal_reeb_correction_zero_iff_horizontal_df_zero
    (f : S3 → ℝ) (α : NativeCotangentField) (B : ActualNativeAlternatingField 2)
    (R : ActualS3NativeTangentField) (hR : ActualS3NativeReebEquations α B R)
    (p : S3) (hμ : actualS3NativeWedgeOneTwo α B p ≠ 0) (hnf : f p ≠ 0)
    (Z : actualS3NativeContactPlane α p)
    (hZ : ∀ v : actualS3NativeContactPlane α p,
      actualS3NativeRestrictedContactTwo α B p ![Z,v] = actualS3NativeConformalHorizontalTarget f α p v) :
    Z = 0 ↔ ∀ v : actualS3NativeContactPlane α p,
      actualS3ContactScaleTangentCovector f p (v : ActualS3Tangent p) = 0 := by
  constructor
  · intro h v
    have e := hZ v
    rw [h,← actual_reeb_alternating_first_linear_true_slots,map_zero] at e
    change 0 = ((f p)^2)⁻¹ * actualS3ContactScaleTangentCovector f p (v : ActualS3Tangent p) at e
    exact (mul_eq_zero.mp e.symm).resolve_left (inv_ne_zero (pow_ne_zero 2 hnf))
  · intro h
    apply actual_s3_native_contact_restriction_has_trivial_left_radical α B R p hμ (hR.1 p) (hR.2 p) Z
    intro v
    rw [hZ v]
    change ((f p)^2)⁻¹ * actualS3ContactScaleTangentCovector f p (v : ActualS3Tangent p) = 0
    rw [h v,mul_zero]

#print axioms actualS3NativeConformalHorizontalTarget
#print axioms actualS3NativeConformalReebPoint
#print axioms actual_s3_native_conformal_reeb_point_has_normalization_and_full_kernel
#print axioms actual_s3_native_conformal_reeb_pointwise_iff_unique_horizontal_formula
#print axioms actual_s3_native_conformal_reeb_correction_zero_iff_horizontal_df_zero
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
