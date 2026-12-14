import CannasHarness.Chapter11OriginalHopfS3PositiveNeighborhood

/-! Independent literal check for Cannas physical PDF p. 74 b001.
The contact values, signed coordinate Hopf field, actual radius
derivative and ambient uniform metric are exposed in the statements. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open Set Filter
open scoped BigOperators Topology InnerProductSpace
open CannasHarness.Smooth.Ch11OriginalHopfPositive

private abbrev RawAmbient := EuclideanSpace ℝ (Fin 4)
private abbrev RawSphere := ↥(Metric.sphere (0 : RawAmbient) 1)

private def rawHopf (p : RawSphere) : RawAmbient :=
  !₂[-2 * p.1 1, 2 * p.1 0, -2 * p.1 3, 2 * p.1 2]

private def rawSigma (p : RawSphere) (v : RawAmbient) : ℝ :=
  (p.1 0 * v 1 + p.1 2 * v 3 - p.1 1 * v 0 - p.1 3 * v 2) / 2

private theorem raw_hopf_eq (p : RawSphere) : rawHopf p = originalHopfField p := by
  ext i
  fin_cases i
  · change -2 * p.1 1 = 2 * (-p.1 1)
    ring
  · rfl
  · change -2 * p.1 3 = 2 * (-p.1 3)
    ring
  · rfl

private theorem raw_sigma_eq (p : RawSphere) (v : RawAmbient) :
    rawSigma p v = originalContactValue p v := by
  unfold rawSigma originalContactValue
  ring

theorem rawOriginalHopfRadialAndContactCalibration (p : RawSphere) :
    (∑ i : Fin 4, (p.1 i)^2) = 1 ∧
    fderiv ℝ (fun x : RawAmbient => ∑ i : Fin 4, (x i)^2) p.1 (rawHopf p) = 0 ∧
    rawSigma p (rawHopf p) = 1 := by
  exact ⟨by rw [← show actualSquaredRadius p.1 = ∑ i : Fin 4, (p.1 i)^2 from rfl,
      actual_radius_squared_is_real_euclidean,actual_unit_sphere_norm,one_pow],
    by
      change IsActualSphereTangent p (rawHopf p)
      rw [raw_hopf_eq]
      exact original_hopf_field_is_actual_sphere_tangent p,
    by rw [raw_sigma_eq,raw_hopf_eq,original_hopf_contact_value_is_one]⟩

theorem rawOriginalP66AllContinuousTangentFieldsInOpenUniformRadiusTwoArePositive
    (X : ActualSphereContinuousFields)
    (h : ∀ p : RawSphere, dist (rawHopf p) (UniformFun.toFun X.1 p) < 2) :
    ∀ p : RawSphere, 0 < rawSigma p (UniformFun.toFun X.1 p) := by
  have hX : X ∈ actualUniformRadiusAtHopf 2 := by
    intro p
    simpa only [raw_hopf_eq] using h p
  intro p
  exact (raw_sigma_eq _ _).symm ▸ original_open_euclidean_radius_two_fields_are_positive hX p

theorem rawOriginalP66PositiveFieldsAreAnActualUniformNeighborhood :
    {X : ActualSphereContinuousFields |
      ∀ p : RawSphere, 0 < rawSigma p (UniformFun.toFun X.1 p)} ∈ 𝓝 originalHopfTangentSection := by
  simp only [raw_sigma_eq]
  exact original_p66_hopf_has_actual_uniform_positive_tangent_field_neighborhood

theorem rawOriginalHopfMarginAndSharpBoundary
    (p : RawSphere) (v : RawAmbient) {δ : ℝ} (h : ‖v - rawHopf p‖ ≤ δ) :
    1-δ/2 ≤ rawSigma p v ∧ ‖(0 : RawAmbient) - rawHopf p‖ = 2 ∧ rawSigma p 0 = 0 := by
  rw [raw_hopf_eq] at h
  rw [raw_hopf_eq,raw_sigma_eq,raw_sigma_eq]
  exact ⟨original_hopf_uniform_positive_margin p v h, (original_hopf_radius_two_sharp p).2⟩

#print axioms rawOriginalHopfRadialAndContactCalibration
#print axioms rawOriginalP66AllContinuousTangentFieldsInOpenUniformRadiusTwoArePositive
#print axioms rawOriginalP66PositiveFieldsAreAnActualUniformNeighborhood
#print axioms rawOriginalHopfMarginAndSharpBoundary
