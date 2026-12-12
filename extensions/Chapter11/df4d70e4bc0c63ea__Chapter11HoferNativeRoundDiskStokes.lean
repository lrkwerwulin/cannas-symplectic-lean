import CannasHarness.Chapter11HoferNativeRoundDiskPolarTensor
import CannasHarness.Chapter11HoferNativeLocalPlaneFormExtension

/-! Signed Stokes on the true open Euclidean round disk. The
boundary is traversed once counterclockwise, the seam is null,
and the inner circles shrink within the original smooth germ. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 520000
noncomputable section
open Set Filter Function MeasureTheory Manifold
open scoped Topology ContDiff Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeDisk
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "χ" => nativeHoferLogPolar
local notation "k" => nativeHoferTurn
local notation "dB" => nativeHoferPlaneExteriorDensity
local notation "circ" => nativeHoferCircleOneFormIntegral

theorem native_hofer_open_annulus_real_stokes
    (B : PlaneOneCoefficients) (hB : ContDiff ℝ ∞ B) (s : ℝ) (n : ℕ) :
    (∫ q in nativeHoferAnnulusImage s n,dB B q ∂volume)=
      circ B (Real.exp (k*s))-circ B (Real.exp (k*(s-(n:ℝ)))) := by
  let W := nativeHoferOpenAnnulusWindow s n
  let W' : Set P := Ioc (s-(n:ℝ)) s ×ˢ Ioc (0:ℝ) 1
  let C := nativeHoferDiskLogPull B
  have hW : MeasurableSet W := native_hofer_open_annulus_window_measurable s n
  have hc : ContDiff ℝ ∞ C := native_hofer_disk_log_pull_smooth B hB
  have hS : s-(n:ℝ)≤s := sub_le_self _ (Nat.cast_nonneg n)
  have hAE : W=ᵐ[(volume:Measure P)] W' := Measure.set_prod_ae_eq Ioo_ae_eq_Ioc Ioo_ae_eq_Ioc
  have hJac := integral_image_eq_integral_abs_det_fderiv_smul (volume:Measure P) hW
    (fun z _=>(native_hofer_log_polar_hasFDerivAt z).hasFDerivWithinAt)
    (native_hofer_log_polar_injOn.mono (native_hofer_open_annulus_window_slit s n)) (dB B)
  have hCont (r : ℝ) :
      Continuous (fun t=>nativePlaneCoefficient B (nativeHoferCircleVelocity r t) (nativeHoferCircle r t)) :=
    (native_hofer_circle_integrand_joint_continuous B hB.continuous).comp (continuous_const.prodMk continuous_id)
  calc
    _=(∫ q in W,dB C q ∂volume) := by
      refine hJac.trans (setIntegral_congr_fun hW (fun q _=>?_))
      change |(nativeHoferLogPolarDerivative q).det| • dB B (χ q)=dB C q
      rw [native_hofer_log_polar_det,abs_of_pos (native_hofer_log_Jacobian_pos q),
        smul_eq_mul,native_hofer_disk_log_pull_positive_density B hB q]
    _=(∫ q in W',dB C q ∂volume) := setIntegral_congr_set hAE
    _=∫ t in (0:ℝ)..1,
        nativePlaneCoefficient C domainT (s,t)-nativePlaneCoefficient C domainT (s-(n:ℝ),t) :=
      actual_plane_period_strip_stokes C hc _ _ hS (native_hofer_disk_log_pull_seam B)
    _=∫ t in (0:ℝ)..1,
        nativePlaneCoefficient B (nativeHoferCircleVelocity (Real.exp (k*s)) t)
          (nativeHoferCircle (Real.exp (k*s)) t)-
        nativePlaneCoefficient B (nativeHoferCircleVelocity (Real.exp (k*(s-(n:ℝ)))) t)
          (nativeHoferCircle (Real.exp (k*(s-(n:ℝ)))) t) := by
      apply intervalIntegral.integral_congr
      intro t _
      exact congrArg₂ (·-·) (native_hofer_disk_log_pull_t_coefficient B s t)
        (native_hofer_disk_log_pull_t_coefficient B (s-(n:ℝ)) t)
    _=_ := intervalIntegral.integral_sub ((hCont _).intervalIntegrable _ _) ((hCont _).intervalIntegrable _ _)

theorem native_hofer_global_round_disk_stokes
    (B : PlaneOneCoefficients) (hB : ContDiff ℝ ∞ B) (r : ℝ) (hr : 0<r) :
    IntegrableOn (dB B) (nativeHoferRoundDisk r) volume ∧
      (∫ q in nativeHoferRoundDisk r,dB B q ∂volume)=circ B r := by
  let s := Real.log r/k
  have hR : Real.exp (k*s)=r := by
    unfold s
    rw [mul_div_cancel₀ _ native_hofer_turn_pos.ne',Real.exp_log hr]
  have hC := native_hofer_plane_exterior_density_continuous B hB
  have hK : IsCompact (nativeHoferRoundClosedDisk r) := native_hofer_round_closed_disk_isCompact hr.le
  have hInt : IntegrableOn (dB B) (nativeHoferRoundDisk r) volume :=
    (hC.continuousOn.integrableOn_compact hK).mono_set (native_hofer_round_disk_subset_closed r)
  refine ⟨hInt,?_⟩
  have hI : IntegrableOn (dB B) (⋃ n,nativeHoferAnnulusImage s n) volume := by
    rw [native_hofer_annulus_image_exhaust,hR]
    exact hInt.mono_set inter_subset_left
  have hL := tendsto_setIntegral_of_monotone (native_hofer_annulus_image_measurable s)
    (native_hofer_annulus_image_mono s) hI
  have hAE := native_hofer_annulus_image_exhaust_ae s
  rw [hR] at hAE
  rw [setIntegral_congr_set hAE] at hL
  have hCnst : Tendsto (fun _ : ℕ=>circ B r) atTop (𝓝 (circ B r)) := tendsto_const_nhds
  have hFlux := hCnst.sub (native_hofer_disk_inner_circle_action_tends_to_zero B hB.continuous s)
  rw [sub_zero] at hFlux
  have hA : Tendsto (fun n=>∫ q in nativeHoferAnnulusImage s n,dB B q ∂volume)
      atTop (𝓝 (circ B r)) := by
    exact hFlux.congr (fun n=>by rw [native_hofer_open_annulus_real_stokes B hB s n,hR])
  exact tendsto_nhds_unique hL hA

/-- Only smoothness of the original form on an open neighborhood of
the closed disk is used. Values and exterior derivatives are those
of the original form at all integrated points. -/
theorem actual_native_local_round_disk_stokes
    (B : PlaneOneCoefficients) {U : Set P} (hU : IsOpen U) (hB : ContDiffOn ℝ ∞ B U)
    (r : ℝ) (hr : 0<r) (hDisk : nativeHoferRoundClosedDisk r⊆U) :
    IntegrableOn (dB B) (nativeHoferRoundDisk r) volume ∧
      (∫ q in nativeHoferRoundDisk r,dB B q ∂volume)=circ B r := by
  obtain ⟨C,hC,hEq⟩ := exists_native_plane_one_form_smooth_extension_near_compact B
    (native_hofer_round_closed_disk_isCompact hr.le) hU hDisk hB
  have hD : EqOn (dB C) (dB B) (nativeHoferRoundDisk r) := by
    intro q hq
    exact congrArg (fun D : P [⋀^Fin 2]→L[ℝ]ℝ=>D ![domainS,domainT])
      (native_plane_form_exterior_eq_of_eventuallyEq C B q
        (hEq q (native_hofer_round_disk_subset_closed r hq)))
  have hM := (native_hofer_round_disk_isOpen r).measurableSet
  have hCirc : circ C r=circ B r := by
    unfold nativeHoferCircleOneFormIntegral
    apply intervalIntegral.integral_congr
    intro t _
    exact congrArg (fun A : P [⋀^Fin 1]→L[ℝ]ℝ=>A ![nativeHoferCircleVelocity r t])
      (hEq (nativeHoferCircle r t) (native_hofer_circle_in_closed_disk r t)).eq_of_nhds
  obtain ⟨hInt,hSt⟩ := native_hofer_global_round_disk_stokes C hC r hr
  exact ⟨hInt.congr_fun hD hM,
    (setIntegral_congr_fun hM hD).symm.trans (hSt.trans hCirc)⟩

#print axioms native_hofer_open_annulus_real_stokes
#print axioms native_hofer_global_round_disk_stokes
#print axioms actual_native_local_round_disk_stokes
end CannasHarness.Smooth.Ch11HoferNativeDisk
