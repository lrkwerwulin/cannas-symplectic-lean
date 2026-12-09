import CannasHarness.CodexAIGCChapter30NativeHigherWeightTopWedge

/-! Genuine Euclidean unit-ball integral of the actual top polynomial
curvature wedge, with the signed interleaved block orientation. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3200000

noncomputable section
open scoped BigOperators
open Set Metric MeasureTheory Module
open ContinuousAlternatingMap
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeHigherWeight

theorem sigma_curvature_topPower_orderedCoeff {n : ℕ} (w : Fin n → ℤ) (z : Model n) :
    (show NativeAlt (Model n) (2*n) from formPower (sigma w).exteriorDerivative n z)
      (orderedPairBasis n) = 2^n * (Nat.factorial n : ℝ) / ∏ i, (w i : ℝ) := by
  rw [sigma_curvature_topPower,ContinuousAlternatingMap.smul_apply,smul_eq_mul,
    wordTensor_id_apply_det,Basis.det_self,mul_one]

/-- Actual signed integral of the real polynomial curvature power on
the unit ball. The integrand is its true alternating tensor evaluated
in the fixed oriented orthonormal block frame. -/
theorem sigma_curvature_unitBallIntegral {m : ℕ} (w : Fin (m+1) → ℤ) :
    (∫ z in ball (0 : Model (m+1)) 1,
      (show NativeAlt (Model (m+1)) (2*(m+1)) from
        formPower (sigma w).exteriorDerivative (m+1) z) (orderedPairBasis (m+1))) =
      (2*Real.pi)^(m+1) / ∏ i, (w i : ℝ) := by
  simp_rw [sigma_curvature_topPower_orderedCoeff]
  rw [setIntegral_const,unitBall_volume_real,smul_eq_mul,mul_pow]
  have hN : (Nat.factorial (m+1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

end CannasHarness.Smooth.NativeHigherWeight
