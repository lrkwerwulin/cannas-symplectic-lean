import CannasHarness.Chapter11HoferNativeLogPolarGeometry
import CannasHarness.Chapter11HoferNativeFiniteHalfCylinderTails

/-! The actual Jacobian change of variables on one slit turn, and
on the one-sided outer end. The terminal angular seam is a null
set, rather than a second counted copy of the negative ray. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3900000
noncomputable section
open scoped ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel

theorem native_hofer_log_polar_lintegral_eq_image
    (S : Set P) (hM : MeasurableSet S) (hS : S⊆nativeHoferLogSlitStrip) (f : P→ℝ≥0∞) :
    (∫⁻ z in S,ENNReal.ofReal (nativeHoferLogJacobian z)*f (nativeHoferLogPolar z) ∂volume)=
      ∫⁻ q in nativeHoferLogPolar '' S,f q ∂volume := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul (volume : Measure P) hM
    (fun z _=>(native_hofer_log_polar_hasFDerivAt z).hasFDerivWithinAt)
    (native_hofer_log_polar_injOn.mono hS)]
  exact setLIntegral_congr_fun hM (fun z _=>by
    rw [native_hofer_log_polar_det,abs_of_pos (native_hofer_log_Jacobian_pos z)])

theorem native_hofer_log_polar_lintegral_full_turn (f : P→ℝ≥0∞) :
    (∫⁻ z in nativeHoferLogSlitStrip,ENNReal.ofReal (nativeHoferLogJacobian z)*f (nativeHoferLogPolar z) ∂volume)=
      ∫⁻ q,f q ∂volume := by
  rw [native_hofer_log_polar_lintegral_eq_image nativeHoferLogSlitStrip
    (MeasurableSet.univ.prod measurableSet_Ioo) (Subset.rfl) f,native_hofer_log_polar_image]
  exact (setLIntegral_congr polarCoord_source_ae_eq_univ).trans (setLIntegral_univ f)

theorem native_hofer_log_polar_lintegral_outer_end_le (f : P→ℝ≥0∞) :
    (∫⁻ z in halfStripBand,ENNReal.ofReal (nativeHoferLogJacobian z)*f (nativeHoferLogPolar z) ∂volume)≤
      ∫⁻ q,f q ∂volume := by
  let S := Ioi (0:ℝ)×ˢ Ioo (0:ℝ) 1
  have hEq : S=ᵐ[(volume : Measure P)] halfStripBand :=
    Measure.set_prod_ae_eq (EventuallyEq.rfl) Ioo_ae_eq_Ioc
  rw [setLIntegral_congr hEq.symm]
  rw [native_hofer_log_polar_lintegral_eq_image S (measurableSet_Ioi.prod measurableSet_Ioo)
    (Set.prod_mono (subset_univ _) Subset.rfl) f]
  exact (lintegral_mono_set (subset_univ _)).trans_eq (setLIntegral_univ f)

#print axioms native_hofer_log_polar_lintegral_eq_image
#print axioms native_hofer_log_polar_lintegral_full_turn
#print axioms native_hofer_log_polar_lintegral_outer_end_le
end CannasHarness.Smooth.Ch11HoferEnergy
