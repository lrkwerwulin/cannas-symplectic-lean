import CannasHarness.Chapter24ActualCyclicTransverseDriftCounterexample

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped ContDiff

namespace CannasHarness.Chapter24ActualCyclicTransverseDriftCounterexampleRaw
open Chapter24ActualDarbouxReductionRows Chapter24ActualCyclicTransverseDriftCounterexample

theorem original_transverse_drift_obstruction_raw (n : ℕ) :
    let U : Set (Full n) := {z | 3 < z.2.2 ∨ z.1.2 ≠ 0}
    let H : Full n → ℝ := fun z =>
      if 0 < z.1.2 then z.2.2 * Real.smoothTransition (3-z.2.2) else 0
    let hold (K : Reduced n → ℝ) (c : ℝ) :=
      ∀ (r : Reduced n) (a : ℝ), ((r.1,a),(r.2,c)) ∈ U → K r = H ((r.1,a),(r.2,c))
    let drift (V : Reduced n → ℝ) (c : ℝ) :=
      ∀ (r : Reduced n) (a : ℝ), ((r.1,a),(r.2,c)) ∈ U →
        V r = fderiv ℝ H ((r.1,a),(r.2,c)) (((0 : N n),0),((0 : N n),1))
    IsOpen U ∧ IsPathConnected U ∧ ContDiffOn ℝ ∞ H U ∧
      (∀ z ∈ U, fderiv ℝ H z (((0 : N n),1),((0 : N n),0)) = 0) ∧
      (∀ r : Reduced n, ∃ a : ℝ, ((r.1,a),(r.2,0)) ∈ U) ∧
      (∃ K : Reduced n → ℝ, ContDiff ℝ ∞ K ∧ hold K 0) ∧
      (¬ ∃ V : Reduced n → ℝ, drift V 0) ∧
      (¬ ∃ K : Reduced n → ℝ, hold K 1) ∧
      (¬ ∃ V : Reduced n → ℝ, drift V 1) := by
  dsimp only
  have eU : {z : Full n | 3 < z.2.2 ∨ z.1.2 ≠ 0} = transverseSlit n := by
    ext z
    change (3 < z.2.2 ∨ z.1.2 ≠ 0) ↔ ((3 < z.2.2 ∨ z.1.2 < 0) ∨ 0 < z.1.2)
    rw [or_assoc]
    exact ⟨Or.imp id lt_or_gt_of_ne,Or.imp id (fun e => e.elim ne_of_lt ne_of_gt)⟩
  rw [eU]
  obtain ⟨hO,hPath⟩ := transverseSlit_open_pathConnected n
  obtain ⟨hH,hcyc⟩ := transverseSlitHamiltonian_smooth_cyclic n
  refine ⟨hO,hPath,hH,hcyc,?_,?_,?_,?_,?_⟩
  · intro r
    exact (transverseSlit_fixed_base_and_disconnected_fibers r 0 (by norm_num)).1
  · refine ⟨fun _ => 0,contDiff_const,?_⟩
    intro r a h
    exact (zeroSlit_hamiltonian_value r a h).symm
  · exact lowerSlit_no_intrinsic_discarded_drift n 0 (by norm_num)
  · intro h
    have e := (lowerSlit_hamiltonian_descends_iff_zero n 1 (by norm_num)).mp h
    norm_num at e
  · exact lowerSlit_no_intrinsic_discarded_drift n 1 (by norm_num)

#print axioms original_transverse_drift_obstruction_raw
end CannasHarness.Chapter24ActualCyclicTransverseDriftCounterexampleRaw
