import CannasHarness.Chapter11HoferNativeReflectedCRActualL2ResidualAE
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The true local convolution of a zero-extended L² function
against a compactly supported smooth scalar kernel. The extension
is considered only as an ordinary integrable function. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12000000
set_option synthInstance.maxHeartbeats 720000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal Convolution
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRKernelApplyRight : W→L[ℝ]ℝ→L[ℝ]W :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ→L[ℝ] W→L[ℝ]W).flip

def nativeHoferCRLocalSmoothKernel (p : P) (ε : ℝ) (q : P→W) (η : P→ℝ) : P→W :=
  (ball p ε).indicator q ⋆[nativeHoferCRKernelApplyRight,ν] η

theorem native_hofer_CR_kernel_zero_extension_L2_and_L1
    (p : P) (ε : ℝ) (q : P→W) (hq : MemLp q 2 (Measure.restrict ν (ball p ε))) :
    MemLp ((ball p ε).indicator q) 2 ν ∧ Integrable ((ball p ε).indicator q) ν := by
  haveI : IsFiniteMeasure (Measure.restrict ν (ball p ε)) :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  exact ⟨(memLp_indicator_iff_restrict measurableSet_ball).mpr hq,
    (integrable_indicator_iff measurableSet_ball).mpr (hq.integrable (by norm_num))⟩

theorem native_hofer_CR_kernel_eq_actual_restricted_integral
    (p : P) (ε : ℝ) (q : P→W) (η : P→ℝ) (x : P) :
    nativeHoferCRLocalSmoothKernel p ε q η x=
      ∫ y,η (x-y) • q y ∂(Measure.restrict ν (ball p ε)) := by
  rw [nativeHoferCRLocalSmoothKernel,convolution_def,←integral_indicator measurableSet_ball]
  apply integral_congr_ae (ae_of_all _ (fun y=>?_))
  change η (x-y) • (ball p ε).indicator q y=(ball p ε).indicator (fun y=>η (x-y) • q y) y
  by_cases h : y∈ball p ε
  · simp [h]
  · simp [h]

theorem native_hofer_CR_kernel_smooth_of_L2
    (p : P) (ε : ℝ) (q : P→W) (hq : MemLp q 2 (Measure.restrict ν (ball p ε)))
    (η : P→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η) :
    ContDiff ℝ ∞ (nativeHoferCRLocalSmoothKernel p ε q η) :=
  hηc.contDiff_convolution_right nativeHoferCRKernelApplyRight
    (native_hofer_CR_kernel_zero_extension_L2_and_L1 p ε q hq).2.locallyIntegrable hη

theorem native_hofer_CR_kernel_derivative_on_kernel
    (p : P) (ε : ℝ) (q : P→W) (hq : MemLp q 2 (Measure.restrict ν (ball p ε)))
    (η : P→ℝ) (hη : ContDiff ℝ 1 η) (hηc : HasCompactSupport η) (x e : P) :
    fderiv ℝ (nativeHoferCRLocalSmoothKernel p ε q η) x e=
      ∫ y,fderiv ℝ η (x-y) e • q y ∂(Measure.restrict ν (ball p ε)) := by
  have hLoc := (native_hofer_CR_kernel_zero_extension_L2_and_L1 p ε q hq).2.locallyIntegrable
  have hD := hηc.hasFDerivAt_convolution_right nativeHoferCRKernelApplyRight hLoc hη x
  change fderiv ℝ ((ball p ε).indicator q ⋆[nativeHoferCRKernelApplyRight,ν] η) x e=_
  rw [hD.fderiv,convolution_precompR_apply nativeHoferCRKernelApplyRight hLoc
    (hηc.fderiv ℝ) (hη.continuous_fderiv one_ne_zero)]
  exact native_hofer_CR_kernel_eq_actual_restricted_integral p ε q (fun y=>fderiv ℝ η y e) x

#print axioms native_hofer_CR_kernel_zero_extension_L2_and_L1
#print axioms native_hofer_CR_kernel_smooth_of_L2
#print axioms native_hofer_CR_kernel_derivative_on_kernel
end CannasHarness.Smooth.Ch11HoferNativeBoundary
