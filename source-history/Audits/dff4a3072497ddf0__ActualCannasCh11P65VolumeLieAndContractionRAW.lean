import CannasHarness.Chapter11OriginalVolume3ActualLieContraction

/-! Independent literal-coordinate audit for the first equivalence
of the equation in Cannas p.65 b010. Real directional derivatives
and the actual determinant, not uninterpreted Lie or volume symbols,
appear in the signed scalar identity. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4500000
noncomputable section
open scoped BigOperators
open CannasHarness.Smooth.Ch11OriginalVolumeContraction

private abbrev RawR3 := Fin 3 → ℝ
private def rawE3 (i : Fin 3) : RawR3 := Pi.single i 1

private def rawJac3 (Γ : ℝ × RawR3 → RawR3) (t : ℝ) (p : RawR3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun q => Γ (t,q)) p (rawE3 i) j

private def rawVel3 (Γ : ℝ × RawR3 → RawR3) (p : RawR3) : RawR3 :=
  fderiv ℝ Γ (0,p) (1,0)

private theorem rawE3_eq_coordinate (i : Fin 3) : rawE3 i = coordinateBasis3 i := by
  funext j
  rw [coordinate_basis3_apply]
  simp [rawE3,Pi.single_apply]

private def auditTop3Eval : Top3 →L[ℝ] ℝ where
  toFun ω := ω coordinateBasis3
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_eval_const (show Fin 3 → X3 from coordinateBasis3)

theorem raw_cannas65_original_coordinate_signed_pullback_derivative
    (g : RawR3 → ℝ) (Γ : ℝ × RawR3 → RawR3) (p : RawR3)
    (hg : DifferentiableAt ℝ g p) (hΓ : ContDiff ℝ 2 Γ)
    (h0 : ∀ x : RawR3, Γ (0,x) = x) :
    deriv (fun t : ℝ => g (Γ (t,p)) * (rawJac3 Γ t p).det) 0 =
      ∑ i : Fin 3, fderiv ℝ (fun x => g x • rawVel3 Γ x) p (rawE3 i) i := by
  have hBase : actualVolumeSlice3 Γ 0 = id := funext h0
  have hD := actual_pullback_volume_derivative_from_exact_jets g (actualVolumeSlice3 Γ)
    (actualZeroTimeGenerator3 Γ) p (fderiv ℝ g p) (actualGeneratorSpatialDerivative3 Γ p)
    hg.hasFDerivAt (actual_zero_time_generator_true_spatial_derivative3 hΓ p) hBase
    (actual_zero_time_velocity3 hΓ p) (actual_zero_time_jacobian_derivative_is_generator_spatial_jet3 hΓ p)
  have hS := (auditTop3Eval.hasFDerivAt.comp_hasDerivAt 0 hD).deriv
  have hF : (fun t : ℝ => auditTop3Eval (actualPullbackVolume3 g (actualVolumeSlice3 Γ) t p)) =
      fun t : ℝ => g (Γ (t,p)) * (rawJac3 Γ t p).det := by
    funext t
    change actualPullbackVolume3 g (actualVolumeSlice3 Γ) t p coordinateBasis3 = _
    rw [actual_pullback_volume_on_basis]
    simp only [actualVolumeDensityInPullback3,actualVolumeSlice3,actualJacobianRows3,rawJac3,rawE3_eq_coordinate]
    rfl
  have hW : DifferentiableAt ℝ (fun x => g x • actualZeroTimeGenerator3 Γ x) p :=
    (hg.hasFDerivAt.smul (actual_zero_time_generator_true_spatial_derivative3 hΓ p)).differentiableAt
  change deriv (fun t => auditTop3Eval (actualPullbackVolume3 g (actualVolumeSlice3 Γ) t p)) 0 =
      actualContractedVolume3Exterior g (actualZeroTimeGenerator3 Γ) p coordinateBasis3 at hS
  rw [hF,actual_contract_exterior_on_coordinate_basis_eq_weighted_divergence _ _ _ hW] at hS
  simpa only [actualWeightedDivergence3,rawVel3,actualZeroTimeGenerator3,rawE3_eq_coordinate] using hS

theorem raw_cannas65_genuine_form_equivalence_of_zero
    (g : RawR3 → ℝ) (Γ : ℝ × RawR3 → RawR3) (p : RawR3)
    (hg : DifferentiableAt ℝ g p) (hΓ : ContDiff ℝ 2 Γ)
    (h0 : ∀ x : RawR3, Γ (0,x) = x) :
    (deriv (fun t => (actualVolume3 g (Γ (t,p))).compContinuousLinearMap
        (fderiv ℝ (fun q => Γ (t,q)) p)) 0 = 0) ↔
      ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ (fun x =>
        (actualVolume3 g x).curryLeft (rawVel3 Γ x)) p) = 0 := by
  have hCube := actual_cannas_p65_coordinate_lie_zero_iff_contracted_volume_closed g Γ p hg hΓ (funext h0)
  have hC : (fun x => (actualVolume3 g x).curryLeft (rawVel3 Γ x)) =
      actualContractedVolume3 g (actualZeroTimeGenerator3 Γ) :=
    funext fun x => (actual_contract_is_left_insertion_into_given_volume g (actualZeroTimeGenerator3 Γ) x).symm
  rw [hC]
  exact hCube

#print axioms raw_cannas65_original_coordinate_signed_pullback_derivative
#print axioms raw_cannas65_genuine_form_equivalence_of_zero
