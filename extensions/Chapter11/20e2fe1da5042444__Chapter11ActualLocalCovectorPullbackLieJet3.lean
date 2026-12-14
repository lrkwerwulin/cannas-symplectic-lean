import CannasHarness.Chapter11ActualS3NativeVolumePullbackGerm

/-! The real operator-valued mixed jet of the same time-space C² germ.
It gives a derivative of the genuine pulled-back continuous linear
covector in its operator norm. No flow composition or existence is
required for this first variation. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 900000

noncomputable section
namespace CannasHarness.Smooth.Ch11OriginalVolumeContraction
open Ch11ActualS3PrimitiveCoordinates Ch11ActualS3RadialTwo
open Filter Set Function
open scoped ContDiff Topology

def actualCoordinateCovectorLieJet3 (A : X3 → Cov) (v : X3 → X3) (p : X3) : Cov :=
  fderiv ℝ A p (v p) + (A p).comp (fderiv ℝ v p)

theorem actual_volume3_germ_zero_time_spatial_operator_derivative
    {Γ : TimeSpace3 → X3} {p : X3}
    (hΓ : ContDiffAt ℝ 2 Γ (0,p)) :
    HasDerivAt (fun t => fderiv ℝ (actualVolumeSlice3 Γ t) p)
      (actualGeneratorSpatialDerivative3 Γ p) 0 := by
  let C : (TimeSpace3 →L[ℝ] X3) →L[ℝ] (X3 →L[ℝ] X3) :=
    (ContinuousLinearMap.compL ℝ X3 TimeSpace3 X3).flip actualSpaceEntry3
  let L := fderiv ℝ (fderiv ℝ Γ) (0,p)
  have hD : HasFDerivAt (fderiv ℝ Γ) L (0,p) :=
    ((hΓ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hA := C.hasFDerivAt.comp_hasDerivAt 0
    (hD.comp_hasDerivAt 0 (actual_temporal_line_derivative3 p 0))
  have ht : ContinuousAt (fun t : ℝ => (t,p)) 0 :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hloc : ∀ᶠ t in 𝓝 (0 : ℝ), DifferentiableAt ℝ Γ (t,p) :=
    ht.eventually (actual_volume3_c2_germ_eventually_differentiable hΓ)
  have hEq : (fun t => fderiv ℝ (actualVolumeSlice3 Γ t) p) =ᶠ[𝓝 (0 : ℝ)]
      fun t => C (fderiv ℝ Γ (t,p)) := by
    filter_upwards [hloc] with t hAt
    exact (hAt.hasFDerivAt.comp p (actual_spatial_line_derivative3 t p)).fderiv
  have hSym := hΓ.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  have hLin : C (L (1,0)) = actualGeneratorSpatialDerivative3 Γ p := by
    apply ContinuousLinearMap.ext
    intro u
    change L (1,0) (actualSpaceEntry3 u) = L (actualSpaceEntry3 u) (1,0)
    exact hSym.eq _ _
  exact (hA.congr_of_eventuallyEq hEq).congr_deriv hLin

theorem actual_coordinate_covector_pullback_derivative_from_true_local_germ
    (A : X3 → Cov) (Γ : TimeSpace3 → X3) (v : X3 → X3) (p : X3)
    (hA : DifferentiableAt ℝ A p) (hΓ : ContDiffAt ℝ 2 Γ (0,p))
    (h0 : actualVolumeSlice3 Γ 0 =ᶠ[𝓝 p] id)
    (hv : actualZeroTimeGenerator3 Γ =ᶠ[𝓝 p] v) :
    HasDerivAt (fun t => actualCoordinatePullOne (actualVolumeSlice3 Γ t) A p)
      (actualCoordinateCovectorLieJet3 A v p) 0 := by
  let φ := actualVolumeSlice3 Γ
  have hp0 : φ 0 p = p := h0.self_of_nhds
  have hD0 : fderiv ℝ (φ 0) p = ContinuousLinearMap.id ℝ X3 := by
    rw [h0.fderiv_eq, fderiv_id]
  have hV : HasFDerivAt v (actualGeneratorSpatialDerivative3 Γ p) p :=
    (actual_volume3_germ_zero_time_generator_spatial_derivative hΓ).congr_of_eventuallyEq hv.symm
  have hP : HasDerivAt (fun t => φ t p) (v p) 0 :=
    (actual_volume3_zero_time_velocity_of_differentiableAt
      (hΓ.differentiableAt (by norm_num))).congr_deriv hv.self_of_nhds
  have hPA : HasDerivAt (fun t => A (φ t p)) (fderiv ℝ A p (v p)) 0 :=
    hA.hasFDerivAt.comp_hasDerivAt_of_eq 0 hP hp0.symm
  have hQ := hPA.clm_comp (actual_volume3_germ_zero_time_spatial_operator_derivative hΓ)
  change HasDerivAt (fun t => actualCoordinatePullOne (φ t) A p)
    ((fderiv ℝ A p (v p)).comp (fderiv ℝ (φ 0) p) +
      (A (φ 0 p)).comp (actualGeneratorSpatialDerivative3 Γ p)) 0 at hQ
  rw [hD0, ContinuousLinearMap.comp_id,hp0,← hV.fderiv] at hQ
  exact hQ

theorem actual_coordinate_covector_lie_jet_cartan_signed_slots
    {A : X3 → Cov} {v : X3 → X3} {p : X3}
    (hA : DifferentiableAt ℝ A p) (hv : DifferentiableAt ℝ v p) (u : X3) :
    actualCoordinateCovectorLieJet3 A v p u =
      actualCoordinateExterior A p ![v p,u] + fderiv ℝ (fun y => A y (v y)) p u := by
  have hD := (hA.hasFDerivAt.clm_apply hv.hasFDerivAt).fderiv
  have hE := actual_coordinate_exterior_on_slots hA ![v p,u]
  change actualCoordinateExterior A p ![v p,u] =
    fderiv ℝ A p (v p) u - fderiv ℝ A p u (v p) at hE
  rw [hE,hD]
  change fderiv ℝ A p (v p) u + A p (fderiv ℝ v p u) =
    fderiv ℝ A p (v p) u - fderiv ℝ A p u (v p) +
      (A p (fderiv ℝ v p u) + fderiv ℝ A p u (v p))
  ring

#print axioms actual_volume3_germ_zero_time_spatial_operator_derivative
#print axioms actual_coordinate_covector_pullback_derivative_from_true_local_germ
#print axioms actual_coordinate_covector_lie_jet_cartan_signed_slots

end CannasHarness.Smooth.Ch11OriginalVolumeContraction
