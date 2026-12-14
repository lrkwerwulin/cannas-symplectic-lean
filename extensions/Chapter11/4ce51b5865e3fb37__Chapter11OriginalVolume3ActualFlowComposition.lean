import CannasHarness.Chapter11OriginalVolume3ActualLieContraction

/-! A genuine jointly C² real coordinate flow: zero time and the
actual composition law are explicit. Each slice has its real
inverse at negative time, and its true Jacobian and volume pullback
compose by the Fréchet chain rule. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000
noncomputable section
namespace CannasHarness.Smooth.Ch11OriginalVolumeContraction

structure ActualC2CoordinateFlow3 (Γ : TimeSpace3 → X3) : Prop where
  joint : ContDiff ℝ 2 Γ
  zero : ∀ p : X3, Γ (0,p) = p
  addition : ∀ (s t : ℝ) (p : X3), Γ (s+t,p) = Γ (s,Γ (t,p))

theorem actual_coordinate_flow3_slice_zero
    {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) :
    actualVolumeSlice3 Γ 0 = id := funext h.zero

theorem actual_coordinate_flow3_negative_time_is_two_sided_inverse
    {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) (t : ℝ) :
    Function.LeftInverse (actualVolumeSlice3 Γ (-t)) (actualVolumeSlice3 Γ t) ∧
    Function.RightInverse (actualVolumeSlice3 Γ (-t)) (actualVolumeSlice3 Γ t) := by
  constructor
  · intro p
    change Γ (-t, Γ (t,p)) = p
    rw [← h.addition,neg_add_cancel,h.zero]
  · intro p
    change Γ (t, Γ (-t,p)) = p
    rw [← h.addition,add_neg_cancel,h.zero]

theorem actual_coordinate_flow3_spatial_differentiable
    {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) (t : ℝ) (p : X3) :
    DifferentiableAt ℝ (actualVolumeSlice3 Γ t) p :=
  (((h.joint.differentiable two_ne_zero (t,p)).hasFDerivAt).comp p
    (actual_spatial_line_derivative3 t p)).differentiableAt

theorem actual_coordinate_flow3_spatial_fderiv_comp
    {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) (s t : ℝ) (p : X3) :
    fderiv ℝ (actualVolumeSlice3 Γ (s+t)) p =
      (fderiv ℝ (actualVolumeSlice3 Γ s) (actualVolumeSlice3 Γ t p)).comp
        (fderiv ℝ (actualVolumeSlice3 Γ t) p) := by
  have hF : actualVolumeSlice3 Γ (s+t) =
      (actualVolumeSlice3 Γ s) ∘ (actualVolumeSlice3 Γ t) := funext (h.addition s t)
  rw [hF]
  exact ((actual_coordinate_flow3_spatial_differentiable h s (actualVolumeSlice3 Γ t p)).hasFDerivAt.comp p
    (actual_coordinate_flow3_spatial_differentiable h t p).hasFDerivAt).fderiv

theorem actual_coordinate_flow3_pullback_volume_comp
    (g : X3 → ℝ) {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ)
    (s t : ℝ) (p : X3) :
    actualPullbackVolume3 g (actualVolumeSlice3 Γ) (s+t) p =
      (actualPullbackVolume3 g (actualVolumeSlice3 Γ) s (actualVolumeSlice3 Γ t p)).compContinuousLinearMap
        (fderiv ℝ (actualVolumeSlice3 Γ t) p) := by
  have hp : actualVolumeSlice3 Γ (s+t) p =
      actualVolumeSlice3 Γ s (actualVolumeSlice3 Γ t p) := h.addition s t p
  unfold actualPullbackVolume3
  rw [hp,actual_coordinate_flow3_spatial_fderiv_comp h s t p]
  rfl

theorem actual_coordinate_flow3_pullback_at_zero
    (g : X3 → ℝ) {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) (p : X3) :
    actualPullbackVolume3 g (actualVolumeSlice3 Γ) 0 p = actualVolume3 g p := by
  unfold actualPullbackVolume3
  rw [actual_coordinate_flow3_slice_zero h,fderiv_id]
  rfl

#print axioms actual_coordinate_flow3_negative_time_is_two_sided_inverse
#print axioms actual_coordinate_flow3_spatial_fderiv_comp
#print axioms actual_coordinate_flow3_pullback_volume_comp
#print axioms actual_coordinate_flow3_pullback_at_zero
end CannasHarness.Smooth.Ch11OriginalVolumeContraction
