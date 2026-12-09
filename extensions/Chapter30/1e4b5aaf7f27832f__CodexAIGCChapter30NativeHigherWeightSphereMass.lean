import CannasHarness.CodexAIGCChapter30NativeHigherWeightSphere
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! The exact genuine Euclidean cone/Haar area of the actual unit sphere.
The signed constant density is integrated with no abstract integration
law. Equating the angular wedge form to this density is separate. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3500000

noncomputable section
open scoped BigOperators ENNReal
open Set Metric Module MeasureTheory
open CannasHarness.Smooth.Ch30CartanPrincipal

namespace CannasHarness.Smooth.NativeHigherWeight

/-- The actual sphere measure obtained by polar radial disintegration
of Euclidean Haar volume, not an arbitrarily normalized probability. -/
def sphereArea (m : ℕ) : Measure (Sphere m) :=
  (volume : Measure (Model (m+1))).toSphere

theorem model_finrank (n : ℕ) : finrank ℝ (Model n) = 2*n := by
  simp [Model]
  omega

theorem unitBall_volume_real (m : ℕ) :
    (volume : Measure (Model (m+1))).real (ball 0 1) =
      Real.pi^(m+1)/(Nat.factorial (m+1) : ℝ) := by
  rw [MeasureTheory.measureReal_def, InnerProductSpace.volume_ball_of_dim_even (model_finrank (m+1))]
  simp [ENNReal.toReal_ofReal,div_nonneg (pow_nonneg Real.pi_pos.le _) (Nat.cast_nonneg _)]

theorem sphereArea_mass (m : ℕ) :
    (sphereArea m).real univ = (2*(m+1) : ℕ) *
      (Real.pi^(m+1)/(Nat.factorial (m+1) : ℝ)) := by
  rw [sphereArea, Measure.toSphere_real_apply_univ, model_finrank, unitBall_volume_real]

/-- Signed putative angular coefficient relative to the outward volume:
the separate wedge identity determines that this is the coefficient.
Here it is an explicit function used to verify the analytic normalization. -/
def boundaryWeightDensity {m : ℕ} (w : Fin (m+1) → ℤ) : ℝ :=
  2^m * (Nat.factorial m : ℝ) / ∏ i, (w i : ℝ)

theorem sphereArea_integral_weightedConstant {m : ℕ} (w : Fin (m+1) → ℤ) :
    (∫ _ : Sphere m, boundaryWeightDensity w ∂sphereArea m) =
      (2*Real.pi)^(m+1) / ∏ i, (w i : ℝ) := by
  rw [integral_const, sphereArea_mass, boundaryWeightDensity, smul_eq_mul, mul_pow, pow_succ, pow_succ,
    Nat.factorial_succ]
  push_cast
  have h1 : (m:ℝ)+1 ≠ 0 := by positivity
  have h2 : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  field_simp

end CannasHarness.Smooth.NativeHigherWeight
