import CannasHarness.Chapter11HoferNativeCRActualWholeNormalizedSmoothing

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 650000
noncomputable section
open Set Metric MeasureTheory Function
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferWholeL2NormalizedSmoothingRaw
local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem exact_product_bochner_whole_L2_L1
    (q : P→W) (hq : MemLp q 2 μ) (η : P→ℝ) (hη : Integrable η μ) :
    let u : P→W := fun x=>∫ y,η (x-y) • q y ∂μ
    (∀ᵐ x ∂μ,Integrable (fun y=>η (x-y) • q y) μ) ∧
    MemLp u 2 μ ∧ (∫ x,‖u x‖^2 ∂μ)≤(∫ y,‖η y‖ ∂μ)^2*(∫ y,‖q y‖^2 ∂μ) ∧
    Real.sqrt (∫ x,‖u x‖^2 ∂μ)≤(∫ y,‖η y‖ ∂μ)*Real.sqrt (∫ y,‖q y‖^2 ∂μ) := by
  exact native_hofer_CR_whole_L2_kernel_Young q hq η hη

theorem exact_same_kernel_for_all_native_zero_extensions (ρ : ℝ) (hρ : 0<ρ) :
    ∃ η : P→ℝ, ContDiff ℝ ∞ η ∧ (∀ x,0≤η x) ∧
      support η=ball (0:P) (ρ/2) ∧ tsupport η⊆ball (0:P) ρ ∧
      (∫ x,η x ∂μ)=1 ∧ (∫ x,‖η x‖ ∂μ)=1 ∧
      ∀ (p : P) (ε : ℝ) (q : P→W),
        MemLp q 2 (Measure.restrict μ (ball p ε))→
        let u : P→W := fun x=>∫ y,η (x-y) • q y ∂(Measure.restrict μ (ball p ε))
        ContDiff ℝ ∞ u ∧ MemLp u 2 μ ∧
        (∫ x,‖u x‖^2 ∂μ)≤(∫ y,‖q y‖^2 ∂(Measure.restrict μ (ball p ε))) := by
  obtain ⟨η,hC,hNN,hS,hT,hM,hN,hA⟩ :=
    actual_native_hofer_CR_exists_shared_local_contractive_kernel ρ hρ
  refine ⟨η,hC,hNN,hS,hT,hM,hN,fun p ε q hq=>?_⟩
  have hEq : (fun x=>∫ y,η (x-y) • q y ∂(Measure.restrict μ (ball p ε)))=
      nativeHoferCRLocalSmoothKernel p ε q η :=
    funext (fun x=>(native_hofer_CR_kernel_eq_actual_restricted_integral p ε q η x).symm)
  let T : (P→W)→Prop := fun u=>ContDiff ℝ ∞ u ∧ MemLp u 2 μ ∧
    (∫ x,‖u x‖^2 ∂μ)≤(∫ y,‖q y‖^2 ∂(Measure.restrict μ (ball p ε)))
  change T (fun x=>∫ y,η (x-y) • q y ∂(Measure.restrict μ (ball p ε)))
  exact Eq.mpr (congrArg T hEq) (hA p ε q hq)

#print axioms exact_product_bochner_whole_L2_L1
#print axioms exact_same_kernel_for_all_native_zero_extensions
end ActualHoferWholeL2NormalizedSmoothingRaw
