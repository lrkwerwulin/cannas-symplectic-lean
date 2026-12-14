import CannasHarness.Chapter11ActualS3SmoothSkewHom

/-! The actual real model inverse from the same bilinear normed
space to continuous alternating two-forms. On the real closed skew
kernel the inverse is lossless. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 850000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo

def actualStereoBilinearToAltTwo : StereoBilinear →L[ℝ] AltTwo :=
  (1 / 2 : ℝ) • ((ContinuousAlternatingMap.alternatizeUncurryFinCLM ℝ X ℝ).comp
    (ContinuousLinearMap.compL ℝ X Cov AltOne covToActualOne))

theorem actual_stereo_bilinear_to_alt_two_on_slots (B : StereoBilinear) (u v : X) :
    actualStereoBilinearToAltTwo B ![u,v] = (1 / 2 : ℝ) * (B u v - B v u) := by
  have hB : HasFDerivAt (fun p => B p) B (0 : X) := B.hasFDerivAt
  have hc : HasFDerivAt (fun A : Cov => covToActualOne A) covToActualOne (B 0) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Cov) (F := AltOne) covToActualOne
  have he : actualStereoBilinearToAltTwo B =
      (1 / 2 : ℝ) • actualCoordinateExterior (fun p => B p) (0 : X) := by
    rw [actualCoordinateExterior,(hc.comp (0 : X) hB).fderiv]
    rfl
  simp only [he,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    actual_coordinate_exterior_on_slots hB.differentiableAt,hB.fderiv,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem actual_stereo_alt_two_model_left_inverse (Ω : AltTwo) :
    actualStereoBilinearToAltTwo (actualTwoContract Ω) = Ω := by
  apply ContinuousAlternatingMap.ext
  intro z
  let u := z 0
  let v := z 1
  have hz : (![u,v] : Fin 2 → X) = z := by
    funext i
    fin_cases i <;> rfl
  rw [← hz,actual_stereo_bilinear_to_alt_two_on_slots,actual_two_contract_apply,
    actual_two_contract_apply,actual_two_slots_swap Ω u v]
  ring

theorem actual_stereo_alt_two_model_right_inverse_is_projection (B : StereoBilinear) :
    actualTwoContract (actualStereoBilinearToAltTwo B) = actualStereoSkewProjection B := by
  apply ContinuousLinearMap.ext
  intro u
  apply ContinuousLinearMap.ext
  intro v
  rw [actual_two_contract_apply,actual_stereo_bilinear_to_alt_two_on_slots,
    actual_stereo_skew_projection_slots]
  ring

theorem actual_stereo_alt_two_model_right_inverse_on_closed_skew (B : StereoBilinear)
    (hB : actualStereoSkewConstraint B = 0) :
    actualTwoContract (actualStereoBilinearToAltTwo B) = B :=
  (actual_stereo_alt_two_model_right_inverse_is_projection B).trans
    (actual_stereo_skew_projection_fixes_kernel B hB)

#print axioms actual_stereo_bilinear_to_alt_two_on_slots
#print axioms actual_stereo_alt_two_model_left_inverse
#print axioms actual_stereo_alt_two_model_right_inverse_is_projection
#print axioms actual_stereo_alt_two_model_right_inverse_on_closed_skew
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
