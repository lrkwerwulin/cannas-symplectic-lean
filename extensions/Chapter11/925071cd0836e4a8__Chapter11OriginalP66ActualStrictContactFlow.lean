import CannasHarness.Chapter11OriginalP66TwoPositiveFormCalibration
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-! The explicit real shear is a genuine smooth global flow of the
same polynomial field. It preserves precisely the actual standard
Darboux contact form and standard volume; this does not replace the
specific contraction equation for that contact form. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open scoped ContDiff
namespace CannasHarness.Smooth.Ch11OriginalPositiveCoordinate
open CannasHarness.Smooth.Ch11OriginalVolumeContraction

def diagnosticFlow (t : ℝ) (p : X3) : X3 := p + t • diagnosticVelocity p

theorem actual_diagnostic_flow_first_coordinate_fixed (t : ℝ) (p : X3) :
    diagnosticFlow t p 0 = p 0 := by
  change p 0+t*0=p 0
  ring

theorem actual_diagnostic_velocity_invariant_along_flow (t : ℝ) (p : X3) :
    diagnosticVelocity (diagnosticFlow t p) = diagnosticVelocity p := by
  unfold diagnosticVelocity
  rw [actual_diagnostic_flow_first_coordinate_fixed]

theorem actual_diagnostic_flow_zero (p : X3) : diagnosticFlow 0 p = p := by
  simp [diagnosticFlow]

theorem actual_diagnostic_flow_composition (s t : ℝ) (p : X3) :
    diagnosticFlow (s+t) p = diagnosticFlow s (diagnosticFlow t p) := by
  change p+(s+t)•diagnosticVelocity p =
     (p+t•diagnosticVelocity p)+s•diagnosticVelocity (diagnosticFlow t p)
  rw [actual_diagnostic_velocity_invariant_along_flow,add_smul]
  rw [← add_assoc]
  exact add_right_comm p (s • diagnosticVelocity p) (t • diagnosticVelocity p)

theorem actual_diagnostic_flow_joint_smooth :
    ContDiff ℝ ∞ (fun q : ℝ × X3 => diagnosticFlow q.1 q.2) := by
  apply contDiff_pi'
  intro i
  have hx (j : Fin 3) : ContDiff ℝ ∞ (fun q : ℝ×X3 => q.2 j) :=
    (coord j).contDiff.comp contDiff_snd
  fin_cases i
  · change ContDiff ℝ ∞ (fun q : ℝ×X3 => q.2 0 + q.1*0)
    exact (hx 0).add (contDiff_fst.mul contDiff_const)
  · change ContDiff ℝ ∞ (fun q : ℝ×X3 => q.2 1 + q.1*(2*q.2 0))
    exact (hx 1).add (contDiff_fst.mul ((contDiff_const : ContDiff ℝ ∞ (fun _ : ℝ×X3 => (2:ℝ))).mul (hx 0)))
  · change ContDiff ℝ ∞ (fun q : ℝ×X3 => q.2 2 + q.1*(1-(q.2 0)^2))
    exact (hx 2).add (contDiff_fst.mul (contDiff_const.sub ((hx 0).pow 2)))

theorem actual_diagnostic_flow_temporal_integral_curve (t : ℝ) (p : X3) :
    HasDerivAt (fun s => diagnosticFlow s p) (diagnosticVelocity (diagnosticFlow t p)) t := by
  rw [actual_diagnostic_velocity_invariant_along_flow]
  let K : ℝ →L[ℝ] X3 := (ContinuousLinearMap.id ℝ ℝ).smulRight (diagnosticVelocity p)
  have hk : HasDerivAt (fun s : ℝ => s • diagnosticVelocity p) (diagnosticVelocity p) t := by
    have hh := (K.hasFDerivAt (x:=t)).hasDerivAt
    change HasDerivAt (fun s : ℝ => s • diagnosticVelocity p) ((1:ℝ) • diagnosticVelocity p) t at hh
    rw [one_smul] at hh
    exact hh
  change HasDerivAt ((fun _ : ℝ => p) + fun s => s • diagnosticVelocity p) (diagnosticVelocity p) t
  simpa only [zero_add] using HasDerivAt.add (hasDerivAt_const t p) hk

def diagnosticVelocityD (p : X3) : X3 →L[ℝ] X3 :=
  ContinuousLinearMap.pi ![0,(2:ℝ)•coord 0,(-(2*p 0))•coord 0]

theorem actual_diagnostic_velocity_has_spatial_derivative (p : X3) :
    HasFDerivAt diagnosticVelocity (diagnosticVelocityD p) p := by
  unfold diagnosticVelocity diagnosticVelocityD
  apply hasFDerivAt_pi.2
  intro i
  fin_cases i
  · exact hasFDerivAt_const (0:ℝ) p
  · exact (coord 0).hasFDerivAt.const_mul 2
  · change HasFDerivAt (primitiveZ ∘ (coord 0)) ((-(2*p 0))•coord 0) p
    exact (actual_diagnostic_primitive_slopes (p 0)).2.comp_hasFDerivAt p (coord 0).hasFDerivAt

theorem actual_diagnostic_flow_spatial_fderiv (t : ℝ) (p u : X3) :
    fderiv ℝ (diagnosticFlow t) p u =
      ![u 0, u 1 + 2*t*u 0, u 2 - 2*t*p 0*u 0] := by
  have hd : HasFDerivAt (diagnosticFlow t)
      (ContinuousLinearMap.id ℝ X3+t•diagnosticVelocityD p) p :=
    HasFDerivAt.add (hasFDerivAt_id p) ((actual_diagnostic_velocity_has_spatial_derivative p).const_smul t)
  rw [hd.fderiv]
  funext i
  fin_cases i
  · change u 0+t*0=u 0
    ring
  · change u 1+t*(2*u 0)=u 1+2*t*u 0
    ring
  · change u 2+t*((-(2*p 0))*u 0)=u 2-2*t*p 0*u 0
    ring

theorem actual_diagnostic_flow_preserves_standard_alpha (t : ℝ) (p : X3) :
    (diagnosticAlpha (diagnosticFlow t p)).compContinuousLinearMap (fderiv ℝ (diagnosticFlow t) p) =
      diagnosticAlpha p := by
  ext u
  change evalActualOne3 (diagnosticAlpha (diagnosticFlow t p)) (fderiv ℝ (diagnosticFlow t) p (u 0)) =
      evalActualOne3 (diagnosticAlpha p) (u 0)
  simp only [diagnosticAlpha,actual_yz_one3_value,id_eq,actual_diagnostic_flow_first_coordinate_fixed,
    actual_diagnostic_flow_spatial_fderiv,one_mul]
  change p 0*(u 0 1+2*t*u 0 0)+(u 0 2-2*t*p 0*u 0 0)=_
  ring

theorem actual_diagnostic_flow_preserves_standard_gamma (t : ℝ) (p : X3) :
    actualStandard3Volume.compContinuousLinearMap (fderiv ℝ (diagnosticFlow t) p) =
      actualStandard3Volume := by
  let A := actualStandard3Volume.compContinuousLinearMap (fderiv ℝ (diagnosticFlow t) p)
  have h : A coordinateBasis3 = 1 := by
    change actualStandard3Volume (fun i => fderiv ℝ (diagnosticFlow t) p (coordinateBasis3 i)) = 1
    rw [actual_standard3_volume_eq_det,Matrix.det_fin_three]
    simp +decide [actual_diagnostic_flow_spatial_fderiv,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,coordinate_basis3_apply]
  change A = actualStandard3Volume
  rw [actual_top3_form_eq_coefficient_times_standard_volume A,h,one_smul]

theorem actual_diagnostic_given_alpha_fails_volume_equation_at_witness :
    actualExteriorOne3 diagnosticAlpha diagnosticWitnessX ≠
      actualStandard3Volume.curryLeft (diagnosticVelocity diagnosticWitnessX) := by
  intro h
  rw [← actual_diagnostic_beta_exterior_is_actual_volume_contraction] at h
  let u : Fin 2 → X3 := ![![1,0,0],![0,1,0]]
  have he := congrArg (fun A : Two3 => A u) h
  rw [actual_diagnostic_alpha_exterior_evaluation,actual_diagnostic_beta_exterior_evaluation] at he
  change (1:ℝ)*1-0*0=(1-(1:ℝ)^2)*(1*1-0*0)+(-(2*1))*(1*0-0*0) at he
  norm_num at he

#print axioms actual_diagnostic_flow_composition
#print axioms actual_diagnostic_flow_joint_smooth
#print axioms actual_diagnostic_flow_temporal_integral_curve
#print axioms actual_diagnostic_flow_spatial_fderiv
#print axioms actual_diagnostic_flow_preserves_standard_alpha
#print axioms actual_diagnostic_flow_preserves_standard_gamma
#print axioms actual_diagnostic_given_alpha_fails_volume_equation_at_witness
end CannasHarness.Smooth.Ch11OriginalPositiveCoordinate
