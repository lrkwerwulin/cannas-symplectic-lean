import CannasHarness.Chapter18ActualOscillatorFlow

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace CannasHarness.RAW.Chapter18ActualOscillatorFlow

open CannasHarness.Chapter18ActualOscillatorFlow

/-- Unit mass and spring, started from unit position and zero momentum:
the actual initial field points down, and the first return is 2π. -/
theorem harmonic_oscillator_unit_phase_first_return :
    HasDerivAt (fun t : ℝ ↦ flow 1 1 t (1,0)) (0,-1) 0 ∧
      flow 1 1 (2*Real.pi) (1,0) = (1,0) ∧
      ∀ t > 0, flow 1 1 t (1,0) = (1,0) → 2*Real.pi ≤ t := by
  have hn : ((1,0):Phase) ≠ 0 := by
    intro h
    have h := congrArg Prod.fst h
    norm_num at h
  have hd := flow_hasDerivAt (m := 1) (k := 1) (by norm_num) (by norm_num) 0 ((1,0):Phase)
  rw [flow_zero (by norm_num) (by norm_num)] at hd
  have ht := flow_first_positive_return (m := 1) (k := 1) (by norm_num) (by norm_num) hn
  norm_num [period,frequency,springScale] at ht
  exact ⟨by simpa [vectorField] using hd,ht.2⟩

#print axioms harmonic_oscillator_unit_phase_first_return
end CannasHarness.RAW.Chapter18ActualOscillatorFlow
