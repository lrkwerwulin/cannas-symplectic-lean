import CannasHarness.Chapter24ActualHW18NorthSeparatrixTrajectory

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter Bundle
open CannasHarness.Smooth CannasHarness.Smooth.Ch24HW18
namespace CannasHW18Exercise2OriginalGate

local instance originalPolarStabilityFinrank : Fact (Module.finrank ℝ Ambient = 2 + 1) := ⟨by simp⟩
local notation "JR" => 𝓘(ℝ,ℝ)
local notation "IP" => 𝓘(ℝ,PendulumPhaseModel)

theorem actual_critical_points_of_H_not_only_joint_critical (p : Phase) :
    mfderiv IP JR actualSphericalPendulumEnergy p = 0 ↔
      p = Bundle.TotalSpace.mk' DualModel southPole 0 ∨
      p = Bundle.TotalSpace.mk' DualModel northPole 0 :=
  actualSphericalPendulumEnergy_critical_iff p

theorem actual_two_stationary_configurations (p : Phase) :
    IsActualOriginalSphericalPendulumIntegralCurveOn (fun _ => p) univ ↔
      p = Bundle.TotalSpace.mk' DualModel southPole 0 ∨
      p = Bundle.TotalSpace.mk' DualModel northPole 0 :=
  actualSphericalPendulum_stationary_iff p

theorem south_strict_minimum_and_compact_energy_levels :
    actualSphericalPendulumEnergy sphericalSouthEquilibrium = -1 ∧
    (∀ p : Phase, p ≠ sphericalSouthEquilibrium → -1 < actualSphericalPendulumEnergy p) ∧
    ∀ c : ℝ, IsCompact {p : Phase | actualSphericalPendulumEnergy p ≤ c} := by
  refine ⟨(actualPendulumSouth_minimum_iff _).2 rfl,?_,actualSphericalPendulumEnergy_closed_sublevel_compact⟩
  intro p hp
  exact (actualPendulumSouth_global_minimum p).lt_of_ne (fun h => hp ((actualPendulumSouth_minimum_iff p).1 h.symm))

theorem southern_retention_in_every_native_phase_neighborhood (W : Set Phase)
    (hW : IsOpen W) (hS : sphericalSouthEquilibrium ∈ W) :
    ∃ V : Set Phase, IsOpen V ∧ sphericalSouthEquilibrium ∈ V ∧ V ⊆ W ∧
      ∀ (γ : ℝ → Phase) (I : Set ℝ), IsOpen I → OrdConnected I →
        IsActualOriginalSphericalPendulumIntegralCurveOn γ I →
          ∀ s ∈ I, γ s ∈ V → ∀ t ∈ I, γ t ∈ W :=
  actualSphericalPendulumSouth_LyapunovStable W hW hS

theorem genuine_north_forward_escape_from_arbitrarily_close_native_data :
    ∃ γ : ℝ → Phase, IsActualOriginalSphericalPendulumIntegralCurveOn γ (Iio 0) ∧
      Tendsto γ atBot (𝓝 sphericalNorthEquilibrium) ∧
      ∃ W : Set Phase, IsOpen W ∧ sphericalNorthEquilibrium ∈ W ∧
        ∀ V : Set Phase, IsOpen V → sphericalNorthEquilibrium ∈ V →
          ∃ t₀ : ℝ, t₀ < -1 ∧ γ t₀ ∈ V ∧ γ (-1) ∉ W := by
  exact ⟨actualNorthSeparatrix,actualNorthSeparatrix_is_trajectory,
    actualNorthSeparatrix_tendsto_north,actualSphericalPendulumNorth_forward_escape⟩

#print axioms actual_critical_points_of_H_not_only_joint_critical
#print axioms actual_two_stationary_configurations
#print axioms south_strict_minimum_and_compact_energy_levels
#print axioms southern_retention_in_every_native_phase_neighborhood
#print axioms genuine_north_forward_escape_from_arbitrarily_close_native_data
end CannasHW18Exercise2OriginalGate
