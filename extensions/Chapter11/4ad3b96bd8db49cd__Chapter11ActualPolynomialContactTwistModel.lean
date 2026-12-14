import CannasHarness.Chapter11ActualS3ContactReebPivotVolume

/-! A genuine polynomial contact covector on the actual three-dimensional
real model. Its literal signed exterior and top-form coefficient are
computed everywhere, including the axis, without polar singularities. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3Stereo Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Ch11ActualS3NativeTangent Ch11OriginalVolumeContraction Ch11OriginalPositiveCoordinate
open scoped ContDiff BigOperators

def twistAmbientRadiusSq (p : X) : ℝ := p 0 ^ 2 + p 1 ^ 2

def actualTwistContactCovector (p : X) : Cov :=
  (1 - 2 * twistAmbientRadiusSq p) • coord 2 +
    (1 - twistAmbientRadiusSq p) • (p 0 • coord 1 - p 1 • coord 0)

theorem actual_twist_contact_covector_has_literal_value (p v : X) :
    actualTwistContactCovector p v =
      (1 - 2 * twistAmbientRadiusSq p) * v 2 +
        (1 - twistAmbientRadiusSq p) * (p 0 * v 1 - p 1 * v 0) := by
  simp only [actualTwistContactCovector,add_apply,
    sub_apply,smul_apply,smul_eq_mul,
    coord,ContinuousLinearMap.proj_apply]

theorem actual_twist_contact_covector_smooth : ContDiff ℝ ∞ actualTwistContactCovector := by
  have h0 : ContDiff ℝ ∞ (fun p : X => p 0) := (coord 0).contDiff
  have h1 : ContDiff ℝ ∞ (fun p : X => p 1) := (coord 1).contDiff
  have hS : ContDiff ℝ ∞ twistAmbientRadiusSq := (h0.pow 2).add (h1.pow 2)
  have hF : ContDiff ℝ ∞ (fun x => 1 - 2 * twistAmbientRadiusSq x) :=
    contDiff_const.sub (contDiff_const.mul hS)
  have hG : ContDiff ℝ ∞ (fun x => 1 - twistAmbientRadiusSq x) := contDiff_const.sub hS
  have hL : ContDiff ℝ ∞ (fun p : X => p 0 • coord 1 - p 1 • coord 0) :=
    (h0.smul contDiff_const).sub (h1.smul contDiff_const)
  exact (hF.smul contDiff_const).add (hG.smul hL)

theorem actual_twist_contact_covector_derivative_in_true_slots (p u v : X) :
    fderiv ℝ actualTwistContactCovector p u v =
      (-2 * v 2 - (p 0 * v 1 - p 1 * v 0)) * (2 * (p 0 * u 0 + p 1 * u 1)) +
        (1 - twistAmbientRadiusSq p) * (u 0 * v 1 - u 1 * v 0) := by
  let ev : Cov →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  have hA := actual_twist_contact_covector_smooth.differentiable (by simp) p
  have hE := (ev.hasFDerivAt.comp p hA.hasFDerivAt).fderiv
  have hE' : fderiv ℝ (fun q => actualTwistContactCovector q v) p u =
      fderiv ℝ actualTwistContactCovector p u v :=
    congrArg (fun L : X →L[ℝ] ℝ => L u) hE
  rw [← hE',show (fun q => actualTwistContactCovector q v) =
    (fun q => (1 - 2 * twistAmbientRadiusSq q) * v 2 +
      (1 - twistAmbientRadiusSq q) * (q 0 * v 1 - q 1 * v 0)) from
        funext fun q => actual_twist_contact_covector_has_literal_value q v]
  have h0 : HasFDerivAt (fun q : X => q 0) (coord 0) p := (coord 0).hasFDerivAt
  have h1 : HasFDerivAt (fun q : X => q 1) (coord 1) p := (coord 1).hasFDerivAt
  have hS := (h0.pow 2).add (h1.pow 2)
  have hF := (hasFDerivAt_const (1 : ℝ) p).sub (hS.const_mul 2)
  have hG := (hasFDerivAt_const (1 : ℝ) p).sub hS
  have hL := (h0.mul_const (v 1)).sub (h1.mul_const (v 0))
  have hD : HasFDerivAt (fun q : X => (1 - 2 * (q 0 ^ 2 + q 1 ^ 2)) * v 2 +
      (1 - (q 0 ^ 2 + q 1 ^ 2)) * (q 0 * v 1 - q 1 * v 0)) _ p :=
    (hF.mul_const (v 2)).add (hG.mul hL)
  unfold twistAmbientRadiusSq
  rw [hD.fderiv]
  simp only [add_apply,sub_apply,
    smul_apply,smul_eq_mul,zero_apply,coord,ContinuousLinearMap.proj_apply]
  norm_num
  ring

def actualTwistContactExterior (p : X) : AltTwo := actualCoordinateExterior actualTwistContactCovector p

theorem actual_twist_contact_exterior_three_true_basis_entries (p : X) :
    actualTwistContactExterior p ![coordinateBasis3 0,coordinateBasis3 1] =
      2 - 4 * twistAmbientRadiusSq p ∧
    actualTwistContactExterior p ![coordinateBasis3 0,coordinateBasis3 2] = -4 * p 0 ∧
    actualTwistContactExterior p ![coordinateBasis3 1,coordinateBasis3 2] = -4 * p 1 := by
  have hA := actual_twist_contact_covector_smooth.differentiable (by simp) p
  have hE (i j : Fin 3) :
      actualTwistContactExterior p ![coordinateBasis3 i,coordinateBasis3 j] =
        fderiv ℝ actualTwistContactCovector p (coordinateBasis3 i) (coordinateBasis3 j) -
          fderiv ℝ actualTwistContactCovector p (coordinateBasis3 j) (coordinateBasis3 i) :=
    actual_coordinate_exterior_on_slots hA ![coordinateBasis3 i,coordinateBasis3 j]
  refine ⟨?_,?_,?_⟩
  · rw [hE,actual_twist_contact_covector_derivative_in_true_slots,
      actual_twist_contact_covector_derivative_in_true_slots]
    norm_num [coordinate_basis3_apply,twistAmbientRadiusSq,← Fin.val_eq_val]
    ring
  · rw [hE,actual_twist_contact_covector_derivative_in_true_slots,
      actual_twist_contact_covector_derivative_in_true_slots]
    norm_num [coordinate_basis3_apply,← Fin.val_eq_val]
    ring
  · rw [hE,actual_twist_contact_covector_derivative_in_true_slots,
      actual_twist_contact_covector_derivative_in_true_slots]
    norm_num [coordinate_basis3_apply,← Fin.val_eq_val]
    ring

theorem actual_twist_contact_top_coefficient (p : X) :
    actualWedgeOneTwo3 (actualTwistContactCovector p) (actualTwistContactExterior p) coordinateBasis3 =
      1 + (2 * twistAmbientRadiusSq p - 1)^2 := by
  obtain ⟨h01,h02,h12⟩ := actual_twist_contact_exterior_three_true_basis_entries p
  rw [actual_contact_reeb_model_wedge_is_same_topological_wedge,
    actual_topological_one_two_three_literal_slots,h01,h02,h12]
  simp only [actual_twist_contact_covector_has_literal_value]
  norm_num [coordinate_basis3_apply,← Fin.val_eq_val]
  unfold twistAmbientRadiusSq
  ring

theorem actual_twist_contact_top_everywhere_nonzero (p : X) :
    actualWedgeOneTwo3 (actualTwistContactCovector p) (actualCoordinateExterior actualTwistContactCovector p) ≠ 0 := by
  intro hz
  have he := congrArg (fun A : Top3 => A coordinateBasis3) hz
  change actualWedgeOneTwo3 (actualTwistContactCovector p) (actualTwistContactExterior p) coordinateBasis3 = 0 at he
  rw [actual_twist_contact_top_coefficient] at he
  nlinarith [sq_nonneg (2 * twistAmbientRadiusSq p - 1)]

#print axioms actual_twist_contact_covector_has_literal_value
#print axioms actual_twist_contact_covector_smooth
#print axioms actual_twist_contact_covector_derivative_in_true_slots
#print axioms actual_twist_contact_exterior_three_true_basis_entries
#print axioms actual_twist_contact_top_coefficient
#print axioms actual_twist_contact_top_everywhere_nonzero

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
