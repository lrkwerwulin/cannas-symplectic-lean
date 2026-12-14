import CannasHarness.Chapter24ActualWeightedStabilizerEffectiveness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000

noncomputable section
open Set Function

namespace CannasHarness.RawChapter24ActualWeightedStabilizerEffectiveness

open Chapter24WeightedFiniteCoordinateChart Chapter24ActualWeightedResidualBall
  Chapter24ActualWeightedStabilizerChart Chapter24ActualWeightedStabilizerRepresentation
  Chapter24ActualWeightedStabilizerEffectiveness

/-- Explicit real derivative in the actual affine coordinates and
effectivity of the very same restricted stabilizer action. -/
theorem raw_actual_weighted_stabilizer_real_derivative_effective
    {n : ℕ} (w : Fin n → ℕ) (i : Fin n) (hi : 0 < w i) (v : Transverse i)
    (r : ℝ) (hr : 0 < r) (g : actualWeightedAffineStabilizer w i v)
    (dx : Transverse i) (t : {j : Fin n // j ≠ i}) :
    letI := actualWeightedStabilizerBallAction w i hi v r
    (fderiv ℝ (fun x : Transverse i => fun j =>
        ((g.val.val : ℂˣ) : ℂ)^w j.val * x j) v dx t =
      ((g.val.val : ℂˣ) : ℂ)^w t.val * dx t) ∧
    (FaithfulSMul (actualWeightedAffineStabilizer w i v) (ActualWeightedStabilizerBall i v r) ↔
      Finset.univ.gcd w = 1) := by
  constructor
  · have h := congrArg (fun A : Transverse i →L[ℝ] Transverse i => A dx t)
      (actualWeightedStabilizer_real_fderiv w i v g)
    change fderiv ℝ (residualScale w i g.val) v dx t = actualWeightedResidualLinear w i g.val dx t at h
    rw [actualWeightedResidualLinear_apply] at h
    exact h
  · exact actualWeightedStabilizerBall_effective_iff w i hi v r hr

#print axioms raw_actual_weighted_stabilizer_real_derivative_effective

end CannasHarness.RawChapter24ActualWeightedStabilizerEffectiveness
