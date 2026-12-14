import CannasHarness.Chapter11OriginalVolume3ActualFlowComposition
import Mathlib.Analysis.Calculus.Deriv.Shift

/-! At every real time, the derivative of the actual pulled-back
top form is the pullback of the actual exterior contraction with
the zero-time velocity. Its literal scalar coefficient follows
the signed weighted Jacobian differential equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3800000
noncomputable section
namespace CannasHarness.Smooth.Ch11OriginalVolumeContraction

theorem actual_coordinate_flow3_volume_has_derivative_at_zero
    (g : X3 → ℝ) {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) (p : X3)
    (hg : DifferentiableAt ℝ g p) :
    HasDerivAt (fun t => actualPullbackVolume3 g (actualVolumeSlice3 Γ) t p)
      (actualContractedVolume3Exterior g (actualZeroTimeGenerator3 Γ) p) 0 :=
  actual_pullback_volume_derivative_from_exact_jets g (actualVolumeSlice3 Γ)
    (actualZeroTimeGenerator3 Γ) p (fderiv ℝ g p) (actualGeneratorSpatialDerivative3 Γ p)
    hg.hasFDerivAt (actual_zero_time_generator_true_spatial_derivative3 h.joint p)
    (actual_coordinate_flow3_slice_zero h) (actual_zero_time_velocity3 h.joint p)
    (actual_zero_time_jacobian_derivative_is_generator_spatial_jet3 h.joint p)

theorem actual_coordinate_flow3_volume_has_derivative_every_time
    (g : X3 → ℝ) (hg : Differentiable ℝ g)
    {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) (t : ℝ) (p : X3) :
    HasDerivAt (fun s => actualPullbackVolume3 g (actualVolumeSlice3 Γ) s p)
      (ContinuousAlternatingMap.compContinuousLinearMap
        (actualContractedVolume3Exterior g (actualZeroTimeGenerator3 Γ) (actualVolumeSlice3 Γ t p))
        (fderiv ℝ (actualVolumeSlice3 Γ t) p)) t := by
  let q := actualVolumeSlice3 Γ t p
  let L := fderiv ℝ (actualVolumeSlice3 Γ t) p
  let T : Top3 →L[ℝ] Top3 := ContinuousAlternatingMap.compContinuousLinearMapCLM L
  let d := T (actualContractedVolume3Exterior g (actualZeroTimeGenerator3 Γ) q)
  have hd := T.hasFDerivAt.comp_hasDerivAt 0 (actual_coordinate_flow3_volume_has_derivative_at_zero g h q (hg q))
  have hF : (fun s => T (actualPullbackVolume3 g (actualVolumeSlice3 Γ) s q)) =
      fun s => actualPullbackVolume3 g (actualVolumeSlice3 Γ) (s+t) p :=
    funext fun s => (actual_coordinate_flow3_pullback_volume_comp g h s t p).symm
  have hd' : HasDerivAt (fun s => actualPullbackVolume3 g (actualVolumeSlice3 Γ) (s+t) p) d 0 := by
    change HasDerivAt (fun s => T (actualPullbackVolume3 g (actualVolumeSlice3 Γ) s q)) d 0 at hd
    rw [hF] at hd
    exact hd
  have hs := HasDerivAt.comp_sub_const t t
    (show HasDerivAt (fun s => actualPullbackVolume3 g (actualVolumeSlice3 Γ) (s+t) p) d (t-t) by
      simpa only [sub_self] using hd')
  have hh : (fun s => actualPullbackVolume3 g (actualVolumeSlice3 Γ) ((s-t)+t) p) =
      (fun s => actualPullbackVolume3 g (actualVolumeSlice3 Γ) s p) := by
    funext s
    rw [sub_add_cancel]
  rw [hh] at hs
  change HasDerivAt (fun s => actualPullbackVolume3 g (actualVolumeSlice3 Γ) s p) d t
  exact hs

theorem actual_coordinate_flow3_signed_weighted_jacobian_derivative
    (g : X3 → ℝ) (hg : Differentiable ℝ g)
    {Γ : TimeSpace3 → X3} (h : ActualC2CoordinateFlow3 Γ) (t : ℝ) (p : X3) :
    HasDerivAt (fun s => actualVolumeDensityInPullback3 g (actualVolumeSlice3 Γ) s p)
      (actualWeightedDivergence3 g (actualZeroTimeGenerator3 Γ) (actualVolumeSlice3 Γ t p) *
        (actualJacobianRows3 (actualVolumeSlice3 Γ t) p).det) t := by
  let E : Top3 →L[ℝ] ℝ := ContinuousAlternatingMap.apply ℝ X3 ℝ coordinateBasis3
  have hF := E.hasFDerivAt.comp_hasDerivAt t
    (actual_coordinate_flow3_volume_has_derivative_every_time g hg h t p)
  let q := actualVolumeSlice3 Γ t p
  have hW : DifferentiableAt ℝ (fun x => g x • actualZeroTimeGenerator3 Γ x) q :=
    ((hg q).hasFDerivAt.smul (actual_zero_time_generator_true_spatial_derivative3 h.joint q)).differentiableAt
  change HasDerivAt (fun s => actualPullbackVolume3 g (actualVolumeSlice3 Γ) s p coordinateBasis3)
    (((actualContractedVolume3Exterior g (actualZeroTimeGenerator3 Γ) q).compContinuousLinearMap
      (fderiv ℝ (actualVolumeSlice3 Γ t) p)) coordinateBasis3) t at hF
  simp only [actual_pullback_volume_on_basis,actual_contract_exterior_is_true_top_form_divergence _ _ _ hW] at hF
  exact hF

#print axioms actual_coordinate_flow3_volume_has_derivative_at_zero
#print axioms actual_coordinate_flow3_volume_has_derivative_every_time
#print axioms actual_coordinate_flow3_signed_weighted_jacobian_derivative
end CannasHarness.Smooth.Ch11OriginalVolumeContraction
