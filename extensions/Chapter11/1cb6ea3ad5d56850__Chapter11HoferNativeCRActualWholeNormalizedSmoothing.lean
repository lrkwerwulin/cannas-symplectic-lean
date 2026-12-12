import CannasHarness.Chapter11HoferNativeCRPositiveMassOneKernel

/-! The whole-space contraction applies to the ordinary zero
extension of all actual local L² data. At each positive radius one
kernel works for every centre, original ball, and input function. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11200000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal Convolution
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

private theorem norm_sq_integral_indicator_ball
    (p : P) (ε : ℝ) (q : P→W) :
    (∫ y,‖(ball p ε).indicator q y‖^2 ∂ν)=
      ∫ y,‖q y‖^2 ∂(Measure.restrict ν (ball p ε)) := by
  rw [←integral_indicator measurableSet_ball]
  apply integral_congr_ae (ae_of_all _ (fun y=>?_))
  by_cases hy : y∈ball p ε <;> simp [hy]

theorem native_hofer_CR_local_normalized_kernel_whole_contraction
    (p : P) (ε : ℝ) (q : P→W) (hq : MemLp q 2 (Measure.restrict ν (ball p ε)))
    (η : P→ℝ) (hη : ContDiff ℝ ∞ η) (hηc : HasCompactSupport η)
    (hUnit : (∫ z,‖η z‖ ∂ν)=1) :
    let u := nativeHoferCRLocalSmoothKernel p ε q η
    ContDiff ℝ ∞ u ∧ MemLp u 2 ν ∧
    (∫ x,‖u x‖^2 ∂ν)≤(∫ y,‖q y‖^2 ∂(Measure.restrict ν (ball p ε))) ∧
    Real.sqrt (∫ x,‖u x‖^2 ∂ν)≤Real.sqrt (∫ y,‖q y‖^2 ∂(Measure.restrict ν (ball p ε))) := by
  dsimp only
  have hExt := (native_hofer_CR_kernel_zero_extension_L2_and_L1 p ε q hq).1
  have hI : Integrable η ν := hη.continuous.integrable_of_hasCompactSupport hηc
  obtain ⟨_hRows,hu,hSquare,hRoot⟩ := native_hofer_CR_whole_L2_kernel_Young _ hExt η hI
  rw [hUnit,one_pow,one_mul,norm_sq_integral_indicator_ball] at hSquare
  rw [hUnit,one_mul,norm_sq_integral_indicator_ball] at hRoot
  exact ⟨native_hofer_CR_kernel_smooth_of_L2 p ε q hq η hη hηc,hu,hSquare,hRoot⟩

theorem actual_native_hofer_CR_exists_shared_local_contractive_kernel (ρ : ℝ) (hρ : 0<ρ) :
    ∃ η : P→ℝ,ContDiff ℝ ∞ η ∧ (∀ x,0≤η x) ∧
      support η=ball (0:P) (ρ/2) ∧ tsupport η⊆ball (0:P) ρ ∧
      (∫ x,η x ∂ν)=1 ∧ (∫ x,‖η x‖ ∂ν)=1 ∧
      ∀ (p : P) (ε : ℝ) (q : P→W),
        MemLp q 2 (Measure.restrict ν (ball p ε))→
        let u := nativeHoferCRLocalSmoothKernel p ε q η
        ContDiff ℝ ∞ u ∧ MemLp u 2 ν ∧
        (∫ x,‖u x‖^2 ∂ν)≤(∫ y,‖q y‖^2 ∂(Measure.restrict ν (ball p ε))) := by
  obtain ⟨η,hη,hNN,hSupp,hTSupp,hc,_hAt,_hi,h1,hNorm1⟩ :=
    native_hofer_CR_exists_smooth_nonnegative_mass_one_kernel ρ hρ
  refine ⟨η,hη,hNN,hSupp,hTSupp,h1,hNorm1,fun p ε q hq=>?_⟩
  obtain ⟨hS,hL,hN,_hR⟩ :=
    native_hofer_CR_local_normalized_kernel_whole_contraction p ε q hq η hη hc hNorm1
  exact ⟨hS,hL,hN⟩

#print axioms native_hofer_CR_local_normalized_kernel_whole_contraction
#print axioms actual_native_hofer_CR_exists_shared_local_contractive_kernel
end CannasHarness.Smooth.Ch11HoferNativeBoundary
