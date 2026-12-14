import CannasHarness.Chapter11OriginalP66ActualStrictContactFlow

/-! Literal audit for the role of the contraction equation in
Cannas physical p.73 b013 / p.74 b002–b005. One actual polynomial
field and actual flow; the two prescribed covectors are audited
by independent coordinate expressions and a genuinely signed witness. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4300000
noncomputable section
open CannasHarness.Smooth.Ch11OriginalVolumeContraction
open CannasHarness.Smooth.Ch11OriginalPositiveCoordinate

private abbrev RawVector := Fin 3 → ℝ
private def rawV (p : RawVector) : RawVector := ![0,2*p 0,1-(p 0)^2]
private def rawPhi (t : ℝ) (p : RawVector) : RawVector :=
  ![p 0,p 1+2*t*p 0,p 2+t*(1-(p 0)^2)]
private def rawAlpha (p w : RawVector) : ℝ := w 2+p 0*w 1
private def rawBeta (p w : RawVector) : ℝ := (p 0-(p 0)^3/3)*w 1+(1-(p 0)^2)*w 2
private def rawBetaOne : RawVector → One3 := yzOneForm (fun x => x-x^3/3) (fun x => 1-x^2)

private theorem rawV_eq : rawV = diagnosticVelocity := rfl
private theorem rawPhi_eq (t : ℝ) : rawPhi t = diagnosticFlow t := by
  funext p i
  fin_cases i
  · change p 0=p 0+t*0
    ring
  · change p 1+2*t*p 0=p 1+t*(2*p 0)
    ring
  · rfl

private theorem rawAlpha_eq (p w : RawVector) :
    rawAlpha p w = evalActualOne3 (diagnosticAlpha p) w := by
  change w 2+p 0*w 1=p 0*w 1+1*w 2
  ring

private theorem rawBeta_eq (p w : RawVector) :
    rawBeta p w = evalActualOne3 (diagnosticBeta p) w := rfl

theorem raw_cannas_positive_strict_field_and_actual_volume_preservation
    (t : ℝ) (p w : RawVector) :
    rawAlpha p (rawV p) = 1+(p 0)^2 ∧
    rawAlpha (rawPhi t p) (fderiv ℝ (rawPhi t) p w) = rawAlpha p w ∧
    actualStandard3Volume.compContinuousLinearMap (fderiv ℝ (rawPhi t) p) = actualStandard3Volume := by
  simp only [rawPhi_eq,rawV_eq,rawAlpha_eq]
  refine ⟨actual_diagnostic_alpha_positive_speed p,?_,actual_diagnostic_flow_preserves_standard_gamma t p⟩
  exact congrArg (fun A : One3 => evalActualOne3 A w) (actual_diagnostic_flow_preserves_standard_alpha t p)

theorem raw_cannas_both_prescribed_forms_strictly_positive (p : RawVector) :
    0 < rawAlpha p (rawV p) ∧ 0 < rawBeta p (rawV p) := by
  simp only [rawAlpha_eq,rawBeta_eq,rawV_eq,actual_diagnostic_alpha_positive_speed,
    actual_diagnostic_beta_positive_speed]
  constructor <;> positivity

theorem raw_cannas_alpha_normalization_really_has_unit_alpha_value (p : RawVector) :
    rawAlpha p ((rawAlpha p (rawV p))⁻¹ • rawV p) = 1 := by
  simp only [rawAlpha_eq,rawV_eq]
  change (yzCovector id (fun _ => 1) p)
      ((evalActualOne3 (diagnosticAlpha p) (diagnosticVelocity p))⁻¹ • diagnosticVelocity p) = 1
  rw [map_smul,smul_eq_mul]
  change (evalActualOne3 (diagnosticAlpha p) (diagnosticVelocity p))⁻¹ *
    evalActualOne3 (diagnosticAlpha p) (diagnosticVelocity p) = 1
  rw [actual_diagnostic_alpha_positive_speed]
  exact inv_mul_cancel₀ (by positivity)

theorem raw_cannas_wrong_prescribed_positive_form_really_fails_signed_reeb_witness :
    actualExteriorOne3 (yzOneForm (fun x => x) (fun _ => 1)) ![1,0,0]
      ![ (1/2 : ℝ) • rawV ![1,0,0], ![1,0,0] ] = -1 := by
  have h : evalActualOne3 (diagnosticAlpha diagnosticWitnessX) (diagnosticVelocity diagnosticWitnessX) = 2 := by
    rw [actual_diagnostic_alpha_positive_speed]
    change 1+(1:ℝ)^2=2
    norm_num
  have hs : diagnosticNormalized diagnosticAlpha diagnosticWitnessX =
      (1/2 : ℝ) • rawV ![1,0,0] := by
    unfold diagnosticNormalized
    rw [h]
    change (2:ℝ)⁻¹ • diagnosticVelocity ![1,0,0] = (1/2:ℝ) • diagnosticVelocity ![1,0,0]
    rw [one_div]
  exact hs ▸ actual_diagnostic_alpha_normalized_signed_failure

theorem raw_cannas_correct_primitive_has_literal_contracted_volume_and_positive_speed
    (p : RawVector) (u : Fin 2 → RawVector) :
    actualExteriorOne3 rawBetaOne p u = Matrix.det (Matrix.vecCons (rawV p) u) ∧
    rawBeta p (rawV p) = 1+(p 0)^4/3 ∧
    ActualCoordinateReebFor rawBetaOne (fun q => (rawBeta q (rawV q))⁻¹ • rawV q) := by
  have hA : rawBetaOne = diagnosticBeta := rfl
  simp only [hA,rawV_eq,rawBeta_eq]
  constructor
  · rw [actual_diagnostic_beta_exterior_is_actual_volume_contraction,
      ContinuousAlternatingMap.curryLeft_apply_apply,actual_standard3_volume_eq_det]
  · exact ⟨actual_diagnostic_beta_positive_speed p,actual_diagnostic_beta_normalized_is_reeb⟩

#print axioms raw_cannas_positive_strict_field_and_actual_volume_preservation
#print axioms raw_cannas_both_prescribed_forms_strictly_positive
#print axioms raw_cannas_alpha_normalization_really_has_unit_alpha_value
#print axioms raw_cannas_wrong_prescribed_positive_form_really_fails_signed_reeb_witness
#print axioms raw_cannas_correct_primitive_has_literal_contracted_volume_and_positive_speed
