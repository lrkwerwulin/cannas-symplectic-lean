import CannasHarness.Chapter11HoferNativeCRCompactIndicatorL2Limit
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10600000
set_option synthInstance.maxHeartbeats 690000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferCompactIndicatorL2LimitRaw
local notation "P" => (ℝ×ℝ)
local notation "W" => (P×P)
local notation "μ" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_shared_unit_mass_kernels_compact_indicator_strong_L2 :
    ∃ ρ : ℕ→ℝ, (∀ n,0<ρ n) ∧ Tendsto ρ atTop (𝓝 0) ∧
    ∃ η : ℕ→P→ℝ,
      (∀ n,ContDiff ℝ ∞ (η n) ∧ (∀ x,0≤η n x) ∧
        tsupport (η n)⊆ball (0:P) (ρ n) ∧ (∫ y,η n y ∂μ)=1) ∧
      ∀ (K : Set P),IsCompact K→∀ (c : W),
        let q := K.indicator (fun _=>c)
        let w : ℕ→P→W := fun n x=>∫ y,η n (x-y) • q y ∂μ
        (∀ n,MemLp (fun x=>w n x-q x) 2 μ) ∧
        Tendsto (fun n=>∫ x,‖w n x-q x‖^2 ∂μ) atTop (𝓝 0) := by
  obtain ⟨U⟩ := native_hofer_CR_exists_actual_concentrating_unit_kernels
  exact ⟨U.radius,U.radius_pos,U.radius_decay,U.kernel,
    fun n=>⟨U.smooth n,U.nonneg n,U.support_bound n,U.unit_integral n⟩,
    fun K hK c=>native_hofer_CR_compact_vector_indicator_strong_squared_L2 U K hK c⟩

#print axioms actual_shared_unit_mass_kernels_compact_indicator_strong_L2
end ActualHoferCompactIndicatorL2LimitRaw
