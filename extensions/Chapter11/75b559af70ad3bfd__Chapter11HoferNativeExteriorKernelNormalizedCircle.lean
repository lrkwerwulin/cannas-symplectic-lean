import CannasHarness.Chapter11HoferNativeExteriorHarmonicDiskKernel
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-! Exact normalization on the literal one-turn original circle.
The primitive is the imaginary part of the actual principal log
of 1−circle/z; its argument stays in the open right half-plane.
The equality follows from the true derivative and identical endpoints. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 22000000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "cx" => Complex.equivRealProdCLM.symm
local notation "k" => nativeHoferTurn

theorem native_hofer_real_circle_continuous (r : ℝ) : Continuous (nativeHoferCircle r) :=
  native_hofer_circle_smooth.continuous.comp (continuous_const.prodMk continuous_id)

theorem native_hofer_exterior_kernel_on_circle_continuous
    {r : ℝ} (hr : 0<r) {z : ℂ} (hz : r<‖z‖) :
    Continuous (fun t=>nativeHoferExteriorDiskTest z (nativeHoferCircle r t)) :=
  (native_hofer_exterior_disk_test_smooth z).continuousOn.comp_continuous
    (native_hofer_real_circle_continuous r) (fun t=>native_hofer_exterior_pole_avoids_closed_disk
      hr hz (native_hofer_circle_in_closed_disk r t))

theorem native_hofer_actual_round_circle_one_eq_zero (r : ℝ) :
    nativeHoferCircle r 1=nativeHoferCircle r 0 := by
  have hθ : k*1-Real.pi=Real.pi := by unfold nativeHoferTurn; ring
  change (r*Real.cos (k*1-Real.pi),r*Real.sin (k*1-Real.pi))=
    (r*Real.cos (k*0-Real.pi),r*Real.sin (k*0-Real.pi))
  rw [hθ]
  simp

theorem native_hofer_actual_complex_circle_hasDerivAt (r t : ℝ) :
    HasDerivAt (fun s=>cx (nativeHoferCircle r s))
      (((k:ℂ)*Complex.I)*cx (nativeHoferCircle r t)) t := by
  have h := Complex.equivRealProdCLM.symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
    (native_hofer_circle_velocity_hasDerivAt r t)
  have he : cx (nativeHoferCircleVelocity r t)=
      ((k:ℂ)*Complex.I)*cx (nativeHoferCircle r t) := by
    let x := nativeHoferCircle r t
    change cx (-(k*x.2), k*x.1)=((k:ℂ)*Complex.I)*cx x
    apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im,Complex.equivRealProdCLM_symm_apply]
  change HasDerivAt (fun s=>cx (nativeHoferCircle r s)) (cx (nativeHoferCircleVelocity r t)) t at h
  exact he ▸ h

private def nativeHoferExteriorCircleLogPhase (r : ℝ) (z : ℂ) (t : ℝ) : ℝ :=
  (Complex.log (1-cx (nativeHoferCircle r t)/z)).im

theorem native_hofer_exterior_circle_log_phase_exact_derivative
    {r : ℝ} (hr : 0<r) {z : ℂ} (hz : r<‖z‖) (t : ℝ) :
    HasDerivAt (nativeHoferExteriorCircleLogPhase r z)
      ((k/2)*(1-nativeHoferExteriorDiskTest z (nativeHoferCircle r t))) t := by
  let x := nativeHoferCircle r t
  let v := cx x
  let q : ℝ→ℂ := fun s=>cx (nativeHoferCircle r s)/z
  have hz0 : z≠0 := norm_ne_zero_iff.mp (ne_of_gt (hr.trans hz))
  have hv : ‖v‖=r := native_round_circle_complex_norm hr (native_hofer_circle_radius_sq r t)
  have hNorm : ‖q t‖<1 := by
    change ‖v/z‖<1
    rw [norm_div,hv,div_lt_one (hr.trans hz)]
    exact hz
  have hSlit : 1-q t∈Complex.slitPlane := by
    rw [sub_eq_add_neg]
    exact Complex.mem_slitPlane_of_norm_lt_one (by simpa only [norm_neg] using hNorm)
  have hD0 : 1-q t≠0 := Complex.slitPlane_ne_zero hSlit
  have hDz : z-v≠0 := native_hofer_exterior_pole_avoids_closed_disk hr hz
    (native_hofer_circle_in_closed_disk r t)
  have hQ : HasDerivAt q (((k:ℂ)*Complex.I)*q t) t := by
    have h := (native_hofer_actual_complex_circle_hasDerivAt r t).const_smul z⁻¹
    change HasDerivAt (fun s=>z⁻¹*cx (nativeHoferCircle r s))
      (z⁻¹*(((k:ℂ)*Complex.I)*v)) t at h
    have hf : (fun s=>z⁻¹*cx (nativeHoferCircle r s))=q := by
      funext s
      change z⁻¹*cx (nativeHoferCircle r s)=cx (nativeHoferCircle r s)/z
      rw [div_eq_mul_inv,mul_comm]
    have hd : z⁻¹*(((k:ℂ)*Complex.I)*v)=((k:ℂ)*Complex.I)*q t := by
      change _=((k:ℂ)*Complex.I)*(v/z)
      rw [div_eq_mul_inv]
      ring
    rwa [hf,hd] at h
  have hLog := (hQ.const_sub (1:ℂ)).clog_real hSlit
  have hPhase := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hLog
  change HasDerivAt (nativeHoferExteriorCircleLogPhase r z)
    (((-(((k:ℂ)*Complex.I)*q t))/(1-q t)).im) t at hPhase
  have hqDiv : (q t)/(1-q t)=v/(z-v) := by
    change (v/z)/(1-v/z)=v/(z-v)
    field_simp [hz0,hD0,hDz]
  have hQe : nativeHoferExteriorDiskTest z x=1+2*((q t)/(1-q t)).re := by
    rw [hqDiv]
    change ((z+v)/(z-v)).re=_
    have he : (z+v)/(z-v)=1+(2:ℂ)*(v/(z-v)) := by
      field_simp [hDz]
      ring
    rw [he,Complex.add_re,Complex.mul_re]
    norm_num
  have hj : ((-(((k:ℂ)*Complex.I)*q t))/(1-q t)).im=
      -k*((q t)/(1-q t)).re := by
    rw [neg_div,mul_div_assoc,Complex.neg_im,Complex.mul_im,Complex.mul_re,Complex.mul_im]
    norm_num
  have hDe : ((-(((k:ℂ)*Complex.I)*q t))/(1-q t)).im=
      (k/2)*(1-nativeHoferExteriorDiskTest z x) := by
    rw [hj,hQe]
    ring
  exact hDe ▸ hPhase

theorem native_hofer_exterior_disk_kernel_one_turn_mass
    {r : ℝ} (hr : 0<r) {z : ℂ} (hz : r<‖z‖) :
    (∫ t in (0:ℝ)..1,nativeHoferExteriorDiskTest z (nativeHoferCircle r t))=1 := by
  let w := fun t=>nativeHoferExteriorDiskTest z (nativeHoferCircle r t)
  have hw : Continuous w := native_hofer_exterior_kernel_on_circle_continuous hr hz
  have hC : Continuous (fun t=>(k/2)*(1-w t)) := continuous_const.mul (continuous_const.sub hw)
  have h1 : nativeHoferExteriorCircleLogPhase r z 1=nativeHoferExteriorCircleLogPhase r z 0 := by
    unfold nativeHoferExteriorCircleLogPhase
    rw [native_hofer_actual_round_circle_one_eq_zero]
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t (_ : t∈uIcc (0:ℝ) 1)=>native_hofer_exterior_circle_log_phase_exact_derivative hr hz t)
    (hC.intervalIntegrable 0 1)
  change (∫ t in (0:ℝ)..1,(k/2)*(1-w t))=_ at hInt
  rw [h1,sub_self,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (intervalIntegrable_const (c:=(1:ℝ))) (hw.intervalIntegrable 0 1),
    intervalIntegral.integral_const,sub_zero,smul_eq_mul,one_mul] at hInt
  have hZ := (mul_eq_zero.mp hInt).resolve_left ((div_pos native_hofer_turn_pos (by norm_num)).ne')
  linarith

#print axioms native_hofer_actual_complex_circle_hasDerivAt
#print axioms native_hofer_exterior_circle_log_phase_exact_derivative
#print axioms native_hofer_exterior_disk_kernel_one_turn_mass
end CannasHarness.Smooth.Ch11HoferNativeBoundary
