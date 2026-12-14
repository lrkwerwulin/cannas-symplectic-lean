import CannasHarness.Chapter17ActualPuncturedPotentialLevi
import Mathlib.Tactic.NormNum

/-! The original potentially ambiguous plus-infinity reading, instantiated
in the raw open complex line with real Fréchet derivatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

noncomputable section
open Set Filter
open scoped ContDiff Topology

namespace RawPuncturedPotential

open CannasHarness.Ch17ActualPuncturedPotential

abbrev RawCStar := {z : ℂ // z ≠ 0}

def rawPotential (z : ℂ) : ℝ := ‖z‖^2 + Real.log (‖z‖^2)

theorem raw_actual_proper_potential_not_exhausting :
    IsProperMap (fun z : RawCStar => rawPotential z.val) ∧
    ¬ Tendsto (fun z : RawCStar => rawPotential z.val) (cocompact RawCStar) atTop := by
  have hEq : (fun z : RawCStar => rawPotential z.val) = puncturedPotential := by
    funext z
    simp [rawPotential,puncturedPotential,scalarPotential,Complex.normSq_eq_norm_sq]
  rw [hEq]
  exact ⟨puncturedPotential_isProper,puncturedPotential_not_positive_exhaustion⟩

theorem raw_native_actual_ddc_unchanged (z : RawCStar) (u v : ℂ) :
    (fderiv ℝ (fun w => fderiv ℝ rawPotential w (Complex.I*u)) z.val v -
      fderiv ℝ (fun w => fderiv ℝ rawPotential w (Complex.I*v)) z.val u)/4 =
      u.re*v.im-u.im*v.re := by
  have h : rawPotential = scalarPotential := by
    funext x
    simp [rawPotential,scalarPotential,Complex.normSq_eq_norm_sq]
  rw [h]
  exact actual_punctured_normalized_ddc z.val z.property u v

/-- The log term changes the individual second derivatives, so the
trace-one Wirtinger output is a cancellation, not a constant Hessian. -/
theorem raw_nonzero_signed_calibration_at_one :
    nativeRealHessianSlot scalarPotential 1 1 1 = 0 ∧
    nativeRealHessianSlot scalarPotential 1 Complex.I Complex.I = 4 ∧
    normalizedDdcPair scalarPotential 1 1 Complex.I = 1 := by
  have h : (1 : ℂ) ≠ 0 := one_ne_zero
  refine ⟨?_,?_,?_⟩
  · rw [actual_punctured_hessian_formula h]
    norm_num [realPair,Complex.normSq_apply]
  · rw [actual_punctured_hessian_formula h]
    norm_num [realPair,Complex.normSq_apply]
  · rw [actual_punctured_normalized_ddc 1 h]
    norm_num

#print axioms raw_actual_proper_potential_not_exhausting
#print axioms raw_native_actual_ddc_unchanged
#print axioms raw_nonzero_signed_calibration_at_one

end RawPuncturedPotential
