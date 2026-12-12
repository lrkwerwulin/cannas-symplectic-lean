import CannasHarness.Chapter11HoferNativeCRCompactIndicatorL2Limit

/-! An additive convolution on the exact stock L² of the physical
plane, with the genuine norm computed from the actual square integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12300000
set_option synthInstance.maxHeartbeats 780000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal Convolution
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

abbrev NativeHoferCRWholeL2 := Lp W 2 ν

theorem native_hofer_CR_vector_Lp_two_norm_toLp
    (μ : Measure P) (u : P→W) (hu : MemLp u 2 μ) :
    ‖hu.toLp u‖=Real.sqrt (∫ z,‖u z‖^2 ∂μ) := by
  have hExp : (2:ℝ≥0∞).toReal=2 := by norm_num
  have hInt : (∫⁻ z,‖u z‖ₑ^(2:ℝ) ∂μ).toReal=∫ z,‖u z‖^2 ∂μ := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (fun _=>sq_nonneg _))
      (show AEStronglyMeasurable (fun z=>‖u z‖^2) μ from hu.aestronglyMeasurable.norm.pow 2)]
    congr 1
    refine lintegral_congr fun z=>?_
    rw [←ofReal_norm,ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (show (0:ℝ)≤2 by norm_num),
      Real.rpow_two]
  rw [Lp.norm_def,eLpNorm_congr_ae hu.coeFn_toLp,
    eLpNorm_eq_lintegral_rpow_enorm_toReal (p:=(2:ℝ≥0∞)) (by norm_num) (by simp),
    hExp,←ENNReal.toReal_rpow,hInt,Real.sqrt_eq_rpow]

theorem native_hofer_CR_whole_kernel_memLp_two
    (q : P→W) (hq : MemLp q 2 ν) (η : P→ℝ) (hη : Integrable η ν) :
    MemLp (nativeHoferCRWholeKernel q η) 2 ν :=
  (native_hofer_CR_whole_L2_kernel_Young q hq η hη).2.1

def nativeHoferCRKernelOnLpTwo (η : P→ℝ) (hη : Integrable η ν)
    (q : NativeHoferCRWholeL2) : NativeHoferCRWholeL2 :=
  (native_hofer_CR_whole_kernel_memLp_two q (Lp.memLp q) η hη).toLp (nativeHoferCRWholeKernel q η)

theorem native_hofer_CR_kernel_on_Lp_two_representative (q : P→W) (hq : MemLp q 2 ν)
    (η : P→ℝ) (hη : Integrable η ν) :
    nativeHoferCRKernelOnLpTwo η hη (hq.toLp q)=
      (native_hofer_CR_whole_kernel_memLp_two q hq η hη).toLp (nativeHoferCRWholeKernel q η) := by
  unfold nativeHoferCRKernelOnLpTwo
  apply MemLp.toLp_congr
  exact EventuallyEq.of_eq (convolution_congr nativeHoferCRKernelApplyRight
    hq.coeFn_toLp (EventuallyEq.rfl (f:=η)))

theorem native_hofer_CR_kernel_on_Lp_two_add (η : P→ℝ) (hη : Integrable η ν)
    (f g : NativeHoferCRWholeL2) :
    nativeHoferCRKernelOnLpTwo η hη (f+g)=
      nativeHoferCRKernelOnLpTwo η hη f+nativeHoferCRKernelOnLpTwo η hη g := by
  let u := nativeHoferCRWholeKernel f η
  let v := nativeHoferCRWholeKernel g η
  have hF := native_hofer_CR_whole_L2_kernel_Young f (Lp.memLp f) η hη
  have hG := native_hofer_CR_whole_L2_kernel_Young g (Lp.memLp g) η hη
  have hf := hF.2.1
  have hg := hG.2.1
  have hCong : nativeHoferCRWholeKernel (↑(f+g):P→W) η=
      nativeHoferCRWholeKernel ((f:P→W)+(g:P→W)) η :=
    convolution_congr nativeHoferCRKernelApplyRight (Lp.coeFn_add f g) (EventuallyEq.rfl (f:=η))
  have hAE : nativeHoferCRWholeKernel (↑(f+g):P→W) η=ᵐ[ν] u+v := by
    rw [hCong]
    filter_upwards [hF.1,hG.1] with x hx hy
    exact ConvolutionExistsAt.add_distrib
      (show ConvolutionExistsAt (f:P→W) η x nativeHoferCRKernelApplyRight ν from hx)
      (show ConvolutionExistsAt (g:P→W) η x nativeHoferCRKernelApplyRight ν from hy)
  unfold nativeHoferCRKernelOnLpTwo
  exact (MemLp.toLp_congr _ (hf.add hg) hAE).trans (hf.toLp_add hg)

theorem native_hofer_CR_kernel_on_Lp_two_sub (η : P→ℝ) (hη : Integrable η ν)
    (f g : NativeHoferCRWholeL2) :
    nativeHoferCRKernelOnLpTwo η hη (f-g)=
      nativeHoferCRKernelOnLpTwo η hη f-nativeHoferCRKernelOnLpTwo η hη g := by
  have h := native_hofer_CR_kernel_on_Lp_two_add η hη (f-g) g
  rw [sub_add_cancel] at h
  exact eq_sub_iff_add_eq.mpr h.symm

def nativeHoferCRConcentratingLpOperator (U : NativeHoferCRMollifierSequence) (n : ℕ)
    (q : NativeHoferCRWholeL2) : NativeHoferCRWholeL2 :=
  nativeHoferCRKernelOnLpTwo (U.kernel n) (integrable_of_integral_eq_one (U.unit_integral n)) q

theorem native_hofer_CR_concentrating_Lp_kernel_norm_le
    (U : NativeHoferCRMollifierSequence) (n : ℕ) (q : NativeHoferCRWholeL2) :
    ‖nativeHoferCRConcentratingLpOperator U n q‖≤‖q‖ := by
  let η := U.kernel n
  have hη : Integrable η ν := integrable_of_integral_eq_one (U.unit_integral n)
  have hOne : (∫ y,‖η y‖ ∂ν)=1 := by
    change (∫ y,‖U.kernel n y‖ ∂ν)=1
    simp_rw [Real.norm_of_nonneg (U.nonneg n _)]
    exact U.unit_integral n
  have h := (native_hofer_CR_whole_L2_kernel_Young q (Lp.memLp q) η hη).2.2.2
  rw [hOne,one_mul] at h
  change ‖(native_hofer_CR_whole_kernel_memLp_two q (Lp.memLp q) η hη).toLp _‖≤‖q‖
  rw [native_hofer_CR_vector_Lp_two_norm_toLp]
  have hR := native_hofer_CR_vector_Lp_two_norm_toLp ν (q:P→W) (Lp.memLp q)
  rw [Lp.toLp_coeFn] at hR
  rwa [hR]

theorem native_hofer_CR_concentrating_Lp_kernel_dist_le
    (U : NativeHoferCRMollifierSequence) (n : ℕ) (f g : NativeHoferCRWholeL2) :
    dist (nativeHoferCRConcentratingLpOperator U n f) (nativeHoferCRConcentratingLpOperator U n g)≤dist f g := by
  rw [dist_eq_norm,dist_eq_norm]
  change ‖nativeHoferCRKernelOnLpTwo _ _ f-nativeHoferCRKernelOnLpTwo _ _ g‖≤‖f-g‖
  rw [←native_hofer_CR_kernel_on_Lp_two_sub]
  exact native_hofer_CR_concentrating_Lp_kernel_norm_le U n (f-g)

#print axioms native_hofer_CR_vector_Lp_two_norm_toLp
#print axioms native_hofer_CR_kernel_on_Lp_two_add
#print axioms native_hofer_CR_concentrating_Lp_kernel_dist_le
end CannasHarness.Smooth.Ch11HoferNativeBoundary
