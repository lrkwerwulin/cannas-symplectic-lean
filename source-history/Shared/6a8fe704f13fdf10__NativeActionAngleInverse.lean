import CannasHarness.NativeActionAngleDifferential
import Mathlib.Topology.Algebra.Module.FiniteDimension

noncomputable section
open scoped BigOperators

namespace CannasHarness.NativeDelzant

def actionAngleScale (b : ℝ) : ℝ := 2 * Real.pi * momentRadius b

theorem actionAngleScale_pos {b : ℝ} (hb : 0 < b) :
    0 < actionAngleScale b := mul_pos (mul_pos (by norm_num) Real.pi_pos) (momentRadius_pos hb)

def inverseActionAngleVelocity (b a : ℝ) (z : ℂ) : ℝ × ℝ :=
  let ζ := z / (periodOnePhase a : ℂ)
  (actionAngleScale b * ζ.re, ζ.im / actionAngleScale b)

private theorem actionAngleVelocity_formula (b a db da : ℝ) :
    actionAngleVelocity b a db da = (periodOnePhase a : ℂ) *
      (((db / actionAngleScale b : ℝ) : ℂ) +
        ((actionAngleScale b * da : ℝ) : ℂ) * Complex.I) := rfl

theorem inverseActionAngleVelocity_left {b : ℝ} (hb : 0 < b) (a db da : ℝ) :
    inverseActionAngleVelocity b a (actionAngleVelocity b a db da) = (db, da) := by
  have hS := (actionAngleScale_pos hb).ne'
  unfold inverseActionAngleVelocity
  dsimp only
  rw [actionAngleVelocity_formula, mul_comm (periodOnePhase a : ℂ),
    mul_div_cancel_right₀ _ (periodOnePhase a).coe_ne_zero]
  apply Prod.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      Complex.I_im, Complex.ofReal_im, mul_zero, zero_mul, sub_self, add_zero]
    field_simp [hS]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, mul_one, mul_zero, add_zero, zero_add]
    exact mul_div_cancel_left₀ _ hS

theorem inverseActionAngleVelocity_right {b : ℝ} (hb : 0 < b) (a : ℝ) (z : ℂ) :
    actionAngleVelocity b a (inverseActionAngleVelocity b a z).1
      (inverseActionAngleVelocity b a z).2 = z := by
  have hS := (actionAngleScale_pos hb).ne'
  let c := (periodOnePhase a : ℂ)
  have hc : c ≠ 0 := (periodOnePhase a).coe_ne_zero
  change actionAngleVelocity b a (actionAngleScale b * (z / c).re)
    ((z / c).im / actionAngleScale b) = z
  rw [actionAngleVelocity_formula, mul_div_cancel_left₀ _ hS,
    mul_div_cancel₀ _ hS, Complex.re_add_im]
  change c * (z / c) = z
  rw [mul_comm, div_mul_cancel₀ _ hc]

def inverseActionAngleFDeriv {n : ℕ} (x : RealAngleLift n) (z : Fin n → ℂ) :
    RealAngleLift n :=
  (fun i => (inverseActionAngleVelocity (x.1 i) (x.2 i) (z i)).1,
   fun i => (inverseActionAngleVelocity (x.1 i) (x.2 i) (z i)).2)

theorem inverseActionAngleFDeriv_left {n : ℕ} {x : RealAngleLift n} (hx : x ∈ positiveLift n) :
    Function.LeftInverse (inverseActionAngleFDeriv x) (fderiv ℝ actionAngleLift x) := by
  intro v
  rw [actionAngleLift_fderiv_apply hx]
  apply Prod.ext <;> funext i
  · exact congrArg Prod.fst (inverseActionAngleVelocity_left (hx i) (x.2 i) (v.1 i) (v.2 i))
  · exact congrArg Prod.snd (inverseActionAngleVelocity_left (hx i) (x.2 i) (v.1 i) (v.2 i))

theorem inverseActionAngleFDeriv_right {n : ℕ} {x : RealAngleLift n} (hx : x ∈ positiveLift n) :
    Function.RightInverse (inverseActionAngleFDeriv x) (fderiv ℝ actionAngleLift x) := by
  intro z
  rw [actionAngleLift_fderiv_apply hx]
  funext i
  exact inverseActionAngleVelocity_right (hx i) (x.2 i) (z i)

/-- The Fréchet differential of the realized standard lifted chart itself
is a continuous linear isomorphism, not a separate linearization model. -/
def actionAngleDifferentialEquiv {n : ℕ} {x : RealAngleLift n} (hx : x ∈ positiveLift n) :
    RealAngleLift n ≃L[ℝ] (Fin n → ℂ) :=
  (LinearEquiv.ofBijective (fderiv ℝ actionAngleLift x).toLinearMap
    ⟨(inverseActionAngleFDeriv_left hx).injective,
     (inverseActionAngleFDeriv_right hx).surjective⟩).toContinuousLinearEquiv

theorem actionAngleDifferentialEquiv_apply {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) (v : RealAngleLift n) :
    actionAngleDifferentialEquiv hx v = fderiv ℝ actionAngleLift x v := rfl

theorem actionAngleDifferentialEquiv_symm_apply {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) (z : Fin n → ℂ) :
    (actionAngleDifferentialEquiv hx).symm z = inverseActionAngleFDeriv x z := by
  apply (actionAngleDifferentialEquiv hx).injective
  rw [ContinuousLinearEquiv.apply_symm_apply, actionAngleDifferentialEquiv_apply]
  exact (inverseActionAngleFDeriv_right hx z).symm


theorem actionAngleLift_hasFDerivAt_equiv {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) :
    HasFDerivAt actionAngleLift (actionAngleDifferentialEquiv hx : RealAngleLift n →L[ℝ] _) x :=
  (actionAngleLift_differentiableAt hx).hasFDerivAt

theorem actionAngleDifferentialEquiv_symplectic {n : ℕ} {x : RealAngleLift n}
    (hx : x ∈ positiveLift n) (v u : RealAngleLift n) :
    standardOmega (actionAngleDifferentialEquiv hx v) (actionAngleDifferentialEquiv hx u) =
      ∑ i, (v.1 i * u.2 i - v.2 i * u.1 i) :=
  standardOmega_fderiv_actionAngle hx v u

end CannasHarness.NativeDelzant
