import CannasHarness.Chapter11OriginalVolume3ActualFlowWeightedTransport
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-! For the actual C² real coordinate flow, the p.65 closed
contraction condition is equivalent to true all-time volume preservation.
We additionally audit the actual signed determinant and prove it
stays positive at every time, not just nonzero at each slice. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
namespace CannasHarness.Smooth.Ch11OriginalVolumeContraction

def ActualAllTimesPreservesVolume3 (g : X3 → ℝ) (Γ : TimeSpace3 → X3) : Prop :=
  ∀ (t : ℝ) (p : X3),
    actualPullbackVolume3 g (actualVolumeSlice3 Γ) t p = actualVolume3 g p

theorem actual_coordinate_flow3_preserves_volume_iff_closed_contraction
    (g : X3 → ℝ) (hg : Differentiable ℝ g)
    {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) :
    ActualAllTimesPreservesVolume3 g Γ ↔
      ∀ p : X3, actualContractedVolume3Exterior g (actualZeroTimeGenerator3 Γ) p = 0 := by
  constructor
  · intro hPres p
    have h0 := actual_coordinate_flow3_volume_has_derivative_at_zero g h p (hg p)
    have hc : (fun t => actualPullbackVolume3 g (actualVolumeSlice3 Γ) t p) =
        (fun _ : ℝ => actualVolume3 g p) := funext fun t => hPres t p
    rw [hc] at h0
    exact h0.unique (hasDerivAt_const (0 : ℝ) (actualVolume3 g p))
  · intro hClosed t p
    have hD (s : ℝ) : HasDerivAt (fun r => actualPullbackVolume3 g (actualVolumeSlice3 Γ) r p) 0 s := by
      have hF := actual_coordinate_flow3_volume_has_derivative_every_time g hg h s p
      change HasDerivAt (fun r => actualPullbackVolume3 g (actualVolumeSlice3 Γ) r p)
        ((ContinuousAlternatingMap.compContinuousLinearMapCLM (fderiv ℝ (actualVolumeSlice3 Γ s) p))
          (actualContractedVolume3Exterior g (actualZeroTimeGenerator3 Γ) (actualVolumeSlice3 Γ s p))) s at hF
      rw [hClosed _,map_zero] at hF
      exact hF
    exact (is_const_of_deriv_eq_zero (fun s => (hD s).differentiableAt)
      (fun s => (hD s).deriv) t 0).trans (actual_coordinate_flow3_pullback_at_zero g h p)

theorem actual_coordinate_flow3_preserves_volume_iff_weighted_divergence_zero
    (g : X3 → ℝ) (hg : Differentiable ℝ g)
    {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) :
    ActualAllTimesPreservesVolume3 g Γ ↔ ∀ p : X3,
      actualWeightedDivergence3 g (actualZeroTimeGenerator3 Γ) p = 0 := by
  rw [actual_coordinate_flow3_preserves_volume_iff_closed_contraction g hg h]
  apply forall_congr'
  intro p
  exact actual_contracted_volume_closed_at_iff_weighted_divergence_zero _ _ p
    ((hg p).hasFDerivAt.smul (actual_zero_time_generator_true_spatial_derivative3 h.joint p)).differentiableAt

theorem actual_all_time_volume_preservation_is_the_signed_weighted_jacobian_identity
    (g : X3 → ℝ) (Γ : TimeSpace3 → X3) :
    ActualAllTimesPreservesVolume3 g Γ ↔ ∀ (t : ℝ) (p : X3),
      g (Γ (t,p)) * (actualJacobianRows3 (actualVolumeSlice3 Γ t) p).det = g p := by
  constructor
  · intro h t p
    have hE : actualPullbackVolume3 g (actualVolumeSlice3 Γ) t p coordinateBasis3 =
        g p * actualStandard3Volume coordinateBasis3 :=
      congrArg (fun w : Top3 => w coordinateBasis3) (h t p)
    rw [actual_pullback_volume_on_basis,actual_standard3_volume_on_coordinate_basis,mul_one] at hE
    exact hE
  · intro h t p
    rw [actual_pullback_volume_is_its_density_times_standard3]
    exact congrArg (fun d : ℝ => d • actualStandard3Volume) (h t p)

theorem actual_coordinate_flow3_jacobian_at_zero
    {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) (p : X3) :
    (actualJacobianRows3 (actualVolumeSlice3 Γ 0) p).det = 1 := by
  rw [actual_coordinate_flow3_slice_zero h,actualJacobianRows3,fderiv_id]
  exact (congrArg Matrix.det coordinate_rows3_is_one).trans Matrix.det_one

theorem actual_coordinate_flow3_signed_jacobian_inverse_product
    {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) (t : ℝ) (p : X3) :
    (actualJacobianRows3 (actualVolumeSlice3 Γ (-t)) (actualVolumeSlice3 Γ t p)).det *
      (actualJacobianRows3 (actualVolumeSlice3 Γ t) p).det = 1 := by
  let g : X3 → ℝ := fun _ => 1
  have hh := actual_coordinate_flow3_pullback_volume_comp g h (-t) t p
  rw [neg_add_cancel,actual_coordinate_flow3_pullback_at_zero g h p,
    actual_pullback_volume_is_its_density_times_standard3] at hh
  have h' : actualStandard3Volume =
      (((actualJacobianRows3 (actualVolumeSlice3 Γ (-t)) (actualVolumeSlice3 Γ t p)).det) •
      actualStandard3Volume).compContinuousLinearMap (fderiv ℝ (actualVolumeSlice3 Γ t) p) := by
    simpa only [actualVolume3,actualVolumeDensityInPullback3,g,one_smul,one_mul] using hh
  have hE : actualStandard3Volume coordinateBasis3 =
      (actualJacobianRows3 (actualVolumeSlice3 Γ (-t)) (actualVolumeSlice3 Γ t p)).det *
      (actualJacobianRows3 (actualVolumeSlice3 Γ t) p).det :=
    congrArg (fun w : Top3 => w coordinateBasis3) h'
  rw [actual_standard3_volume_on_coordinate_basis] at hE
  exact hE.symm

theorem actual_coordinate_flow3_signed_jacobian_is_positive
    {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) (t : ℝ) (p : X3) :
    0 < (actualJacobianRows3 (actualVolumeSlice3 Γ t) p).det := by
  let J : ℝ → ℝ := fun s => (actualJacobianRows3 (actualVolumeSlice3 Γ s) p).det
  have hJ (s : ℝ) : J s ≠ 0 := by
    intro h0
    have hP := actual_coordinate_flow3_signed_jacobian_inverse_product h s p
    change _ * J s = 1 at hP
    rw [h0,mul_zero] at hP
    exact zero_ne_one hP
  have hC : Continuous J := by
    apply Differentiable.continuous (𝕜 := ℝ)
    intro s
    have hD := actual_coordinate_flow3_signed_weighted_jacobian_derivative (fun _ : X3 => (1 : ℝ))
      (differentiable_const _) h s p
    apply HasDerivAt.differentiableAt
    simpa only [J,actualVolumeDensityInPullback3,one_mul] using hD
  change 0 < J t
  by_contra! hT
  have h0 : J 0 = 1 := actual_coordinate_flow3_jacobian_at_zero h p
  have hUp : 0 ≤ J 0 := by rw [h0]; exact zero_le_one
  obtain ⟨s,hs⟩ := mem_range_of_exists_le_of_exists_ge hC ⟨t,hT⟩ ⟨0,hUp⟩
  exact hJ s hs

#print axioms actual_coordinate_flow3_preserves_volume_iff_closed_contraction
#print axioms actual_coordinate_flow3_preserves_volume_iff_weighted_divergence_zero
#print axioms actual_all_time_volume_preservation_is_the_signed_weighted_jacobian_identity
#print axioms actual_coordinate_flow3_signed_jacobian_inverse_product
#print axioms actual_coordinate_flow3_signed_jacobian_is_positive
end CannasHarness.Smooth.Ch11OriginalVolumeContraction
