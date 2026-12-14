import CannasHarness.Chapter11OriginalVolume3ActualFlowPreservationIff

/-! Literal signed Jacobian and weighted-divergence audit for the
all-time native criterion near the first equivalence of Cannas
p.65 b010. The time law and signed determinant are actual formulas. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3700000
noncomputable section
open scoped BigOperators
open CannasHarness.Smooth.Ch11OriginalVolumeContraction

private abbrev RawR3 := Fin 3 → ℝ
private def rawE (i : Fin 3) : RawR3 := Pi.single i 1
private def rawJac (Γ : ℝ × RawR3 → RawR3) (t : ℝ) (p : RawR3) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => fderiv ℝ (fun q => Γ (t,q)) p (rawE i) j

private theorem rawE_eq (i : Fin 3) : rawE i = coordinateBasis3 i := by
  funext j
  rw [coordinate_basis3_apply]
  simp [rawE,Pi.single_apply]

private def rawVel (Γ : ℝ × RawR3 → RawR3) (p : RawR3) :=
  fderiv ℝ Γ (0,p) (1,0)

private def rawDiv (g : RawR3 → ℝ) (Γ : ℝ × RawR3 → RawR3) (p : RawR3) :=
  ∑ i : Fin 3, fderiv ℝ (fun q => g q • rawVel Γ q) p (rawE i) i

private theorem rawJac_eq (Γ : ℝ × RawR3 → RawR3) (t : ℝ) (p : RawR3) :
    rawJac Γ t p = actualJacobianRows3 (actualVolumeSlice3 Γ t) p := by
  simp only [rawJac,rawE_eq,actualJacobianRows3]
  rfl

private theorem rawDiv_eq (g : RawR3 → ℝ) (Γ : ℝ × RawR3 → RawR3) (p : RawR3) :
    rawDiv g Γ p = actualWeightedDivergence3 g (actualZeroTimeGenerator3 Γ) p := by
  simp only [rawDiv,rawE_eq,rawVel,actualWeightedDivergence3,actualZeroTimeGenerator3]

theorem raw_cannas65_signed_weighted_jacobian_time_derivative_actual_flow
    (g : RawR3 → ℝ) (hg : Differentiable ℝ g) (Γ : ℝ × RawR3 → RawR3)
    (h₀ : ∀ p, Γ (0,p)=p) (h₂ : ContDiff ℝ 2 Γ)
    (hAdd : ∀ s t p,Γ (s+t,p)=Γ (s,Γ (t,p))) (t : ℝ) (p : RawR3) :
    HasDerivAt (fun s => g (Γ (s,p)) * (rawJac Γ s p).det)
      (rawDiv g Γ (Γ (t,p)) * (rawJac Γ t p).det) t := by
  let h : ActualC2CoordinateFlow3 Γ := ⟨h₂,h₀,hAdd⟩
  simpa only [rawDiv_eq,rawJac_eq,actualVolumeDensityInPullback3,actualVolumeSlice3] using
    actual_coordinate_flow3_signed_weighted_jacobian_derivative g hg h t p

theorem raw_cannas65_true_all_time_signed_volume_iff_literal_weighted_divergence_zero
    (g : RawR3 → ℝ) (hg : Differentiable ℝ g) (Γ : ℝ × RawR3 → RawR3)
    (h₀ : ∀ p, Γ (0,p)=p) (h₂ : ContDiff ℝ 2 Γ)
    (hAdd : ∀ s t p,Γ (s+t,p)=Γ (s,Γ (t,p))) :
    (∀ t p, g (Γ (t,p)) * (rawJac Γ t p).det = g p) ↔
      ∀ p, rawDiv g Γ p = 0 := by
  let h : ActualC2CoordinateFlow3 Γ := ⟨h₂,h₀,hAdd⟩
  simp only [rawJac_eq,rawDiv_eq]
  exact (actual_all_time_volume_preservation_is_the_signed_weighted_jacobian_identity g Γ).symm.trans
    (actual_coordinate_flow3_preserves_volume_iff_weighted_divergence_zero g hg h)

theorem raw_cannas65_true_coordinate_flow_jacobians_are_positive
    (Γ : ℝ × RawR3 → RawR3) (h₀ : ∀ p, Γ (0,p)=p) (h₂ : ContDiff ℝ 2 Γ)
    (hAdd : ∀ s t p,Γ (s+t,p)=Γ (s,Γ (t,p))) (t : ℝ) (p : RawR3) :
    0 < (rawJac Γ t p).det := by
  rw [rawJac_eq]
  exact actual_coordinate_flow3_signed_jacobian_is_positive ⟨h₂,h₀,hAdd⟩ t p

#print axioms raw_cannas65_signed_weighted_jacobian_time_derivative_actual_flow
#print axioms raw_cannas65_true_all_time_signed_volume_iff_literal_weighted_divergence_zero
#print axioms raw_cannas65_true_coordinate_flow_jacobians_are_positive
