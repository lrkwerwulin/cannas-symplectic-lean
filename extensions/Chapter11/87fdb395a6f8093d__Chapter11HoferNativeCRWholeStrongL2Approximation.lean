import CannasHarness.Chapter11HoferNativeCRLpTwoIndicatorDensity

/-! Strong L² approximation for the actual whole-space Bochner
convolution, and its specialization to ordinary local zero extension. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12500000
set_option synthInstance.maxHeartbeats 790000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_native_hofer_CR_whole_kernel_strong_L2_approximation
    (U : NativeHoferCRMollifierSequence) (q : P→W) (hq : MemLp q 2 ν) :
    let e := fun n x=>nativeHoferCRWholeKernel q (U.kernel n) x-q x
    (∀ n,MemLp (e n) 2 ν) ∧
    Tendsto (fun n=>∫ x,‖e n x‖^2 ∂ν) atTop (𝓝 0) := by
  dsimp only
  have hConv (n : ℕ) := native_hofer_CR_whole_kernel_memLp_two q hq (U.kernel n)
    (integrable_of_integral_eq_one (U.unit_integral n))
  refine ⟨fun n=>(hConv n).sub hq,?_⟩
  have hT := tendsto_iff_dist_tendsto_zero.mp
    (native_hofer_CR_concentrating_Lp_kernel_tends U (hq.toLp q))
  have hT₂ : Tendsto (fun n=>(dist
      (nativeHoferCRConcentratingLpOperator U n (hq.toLp q)) (hq.toLp q))^2) atTop (𝓝 0) := by
    simpa only [zero_pow (show (2:ℕ)≠0 by decide)] using hT.pow 2
  apply hT₂.congr
  intro n
  rw [native_hofer_CR_concentrating_Lp_kernel_error_distance U n q hq,
    Real.sq_sqrt (integral_nonneg (fun _=>sq_nonneg _))]

theorem actual_native_hofer_CR_local_kernel_strong_L2_approximation
    (U : NativeHoferCRMollifierSequence) (p : P) (ε : ℝ)
    (q : P→W) (hq : MemLp q 2 (Measure.restrict ν (ball p ε))) :
    let e := fun n x=>nativeHoferCRLocalSmoothKernel p ε q (U.kernel n) x-
      (ball p ε).indicator q x
    (∀ n,MemLp (e n) 2 ν) ∧
    Tendsto (fun n=>∫ x,‖e n x‖^2 ∂ν) atTop (𝓝 0) :=
  actual_native_hofer_CR_whole_kernel_strong_L2_approximation U ((ball p ε).indicator q)
    (native_hofer_CR_kernel_zero_extension_L2_and_L1 p ε q hq).1

#print axioms actual_native_hofer_CR_whole_kernel_strong_L2_approximation
#print axioms actual_native_hofer_CR_local_kernel_strong_L2_approximation
end CannasHarness.Smooth.Ch11HoferNativeBoundary
