import CannasHarness.Chapter11HoferNativeCRWholeStrongL2Approximation
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 11500000
set_option synthInstance.maxHeartbeats 750000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferWholeStrongL2ApproximationRaw
local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_shared_unit_mass_kernels_approximate_every_L2_function :
    ∃ ρ : ℕ→ℝ,(∀ n,0<ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
    ∃ η : ℕ→P→ℝ,
      (∀ n,ContDiff ℝ ∞ (η n) ∧ (∀ x,0≤η n x) ∧
        tsupport (η n)⊆ball (0:P) (ρ n) ∧ (∫ y,η n y ∂μ)=1) ∧
      ∀ (q : P→W),MemLp q 2 μ→
        let e : ℕ→P→W := fun n x=>(∫ y,η n (x-y) • q y ∂μ)-q x
        (∀ n,MemLp (e n) 2 μ) ∧
        Tendsto (fun n=>∫ x,‖e n x‖^2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨U⟩ := native_hofer_CR_exists_actual_concentrating_unit_kernels
  exact ⟨U.radius,U.radius_pos,U.radius_decay,U.kernel,
    fun n=>⟨U.smooth n,U.nonneg n,U.support_bound n,U.unit_integral n⟩,
    fun q hq=>actual_native_hofer_CR_whole_kernel_strong_L2_approximation U q hq⟩

theorem actual_same_kernels_approximate_ordinary_zero_extended_local_L2
    (U : NativeHoferCRMollifierSequence) (p : P) (ε : ℝ) (q : P→W)
    (hq : MemLp q 2 (Measure.restrict μ (ball p ε))) :
    let e : ℕ→P→W := fun n x=>(∫ y, U.kernel n (x-y) • (ball p ε).indicator q y ∂μ)-
      (ball p ε).indicator q x
    (∀ n,MemLp (e n) 2 μ) ∧
    Tendsto (fun n=>∫ x,‖e n x‖^2 ∂μ) atTop (𝓝 0) :=
  actual_native_hofer_CR_local_kernel_strong_L2_approximation U p ε q hq

#print axioms actual_shared_unit_mass_kernels_approximate_every_L2_function
#print axioms actual_same_kernels_approximate_ordinary_zero_extended_local_L2
end ActualHoferWholeStrongL2ApproximationRaw
