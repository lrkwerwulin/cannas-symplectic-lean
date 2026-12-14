import CannasHarness.Chapter18ActualOscillatorEnergyOrbit

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CannasHarness.RAW.Chapter18ActualOscillatorEnergyOrbit

open CannasHarness.Chapter18ActualOscillatorFlow
  CannasHarness.Chapter18ActualOscillatorEnergyOrbit

/-- Two literal perpendicular points of the original positive level
are in the same orbit, and this actual energy derivative is onto. -/
theorem actual_unit_energy_level_orbit :
    (∃ t : ℝ, flow 1 1 t (1,0) = (0,-1)) ∧
      Function.Surjective (fderiv ℝ (energy 1 1) ((1,0):Phase)) := by
  let x : EnergyLevel 1 1 (1/2) := ⟨(1,0),by norm_num [energy]⟩
  let y : EnergyLevel 1 1 (1/2) := ⟨(0,-1),by norm_num [energy]⟩
  exact ⟨positive_energy_single_time_orbit (by norm_num) (by norm_num) (by norm_num) x y,
    positive_energy_level_regular (by norm_num) (by norm_num) x⟩

#print axioms actual_unit_energy_level_orbit
end CannasHarness.RAW.Chapter18ActualOscillatorEnergyOrbit
