import CannasHarness.NativeTorusFreeChart
import Mathlib.Analysis.SpecialFunctions.Sqrt

noncomputable section
open scoped NNReal BigOperators

namespace CannasHarness.NativeDelzant

def momentRadius (b : ℝ) : ℝ := Real.sqrt (b / Real.pi)

def periodOnePhase (a : ℝ) : Circle := AddCircle.toCircle (a : AddCircle (1 : ℝ))

def actionAnglePoint (b a : ℝ) : ℂ := (periodOnePhase a : ℂ) * (momentRadius b : ℂ)

def actionAngleVelocity (b a db da : ℝ) : ℂ :=
  (periodOnePhase a : ℂ) *
    ((db / (2 * Real.pi * momentRadius b) : ℝ) +
      ((2 * Real.pi * momentRadius b * da : ℝ) : ℂ) * Complex.I)

theorem momentRadius_pos {b : ℝ} (hb : 0 < b) : 0 < momentRadius b :=
  Real.sqrt_pos_of_pos (div_pos hb Real.pi_pos)

theorem momentRadius_line {b : ℝ} (hb : 0 < b) (db : ℝ) :
    HasDerivAt (fun t : ℝ => momentRadius (b + t * db))
      (db / (2 * Real.pi * momentRadius b)) 0 := by
  have h₀ : HasDerivAt (fun t : ℝ => b + t * db) db 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const db).const_add b
  have h₁ := h₀.div_const Real.pi
  have h₂ : HasDerivAt Real.sqrt (1 / (2 * momentRadius b)) ((b + 0 * db) / Real.pi) := by
    simpa [momentRadius] using Real.hasDerivAt_sqrt (div_pos hb Real.pi_pos).ne'
  have heq : (1 / (2 * momentRadius b)) * (db / Real.pi) =
      db / (2 * Real.pi * momentRadius b) := by
    field_simp [Real.pi_ne_zero, (momentRadius_pos hb).ne']
  simpa only [Function.comp_def, momentRadius] using
    (heq ▸ h₂.comp 0 h₁)

theorem periodOnePhase_line (a da : ℝ) :
    HasDerivAt (fun t : ℝ => (periodOnePhase (a + t * da) : ℂ))
      ((periodOnePhase a : ℂ) * (((2 * Real.pi * da : ℝ) : ℂ) * Complex.I)) 0 := by
  let phase : ℝ → ℂ := fun t => (periodOnePhase (t * da) : ℂ) * (periodOnePhase a : ℂ)
  have h := coordinateRotation_velocity (n := 1) (fun _ => da)
    (fun _ => (periodOnePhase a : ℂ)) 0
  have h' : HasDerivAt phase
      ((((2 * Real.pi * da : ℝ) : ℂ) * Complex.I) * (periodOnePhase a : ℂ)) 0 := h
  have heq : (fun t : ℝ => (periodOnePhase (a + t * da) : ℂ)) = phase := by
    funext t
    simp [phase, periodOnePhase, AddCircle.toCircle_add, mul_comm]
  simpa only [heq, mul_comm (periodOnePhase a : ℂ)] using h'

theorem actionAnglePoint_line {b : ℝ} (hb : 0 < b) (a db da : ℝ) :
    HasDerivAt (fun t : ℝ => actionAnglePoint (b + t * db) (a + t * da))
      (actionAngleVelocity b a db da) 0 := by
  have hR := (momentRadius_line hb db).ofReal_comp
  have hp := (periodOnePhase_line a da).mul hR
  simp only [zero_mul, add_zero] at hp
  have heq : actionAngleVelocity b a db da =
      (periodOnePhase a : ℂ) * (((2 * Real.pi * da : ℝ) : ℂ) * Complex.I) *
        (momentRadius b : ℂ) +
      (periodOnePhase a : ℂ) * (↑(db / (2 * Real.pi * momentRadius b)) : ℂ) := by
    unfold actionAngleVelocity
    push_cast
    ring
  rw [heq]
  exact hp

theorem coordinateOmega_actionAngle {b : ℝ} (hb : 0 < b) (a db da eb ea : ℝ) :
    coordinateOmega (actionAngleVelocity b a db da) (actionAngleVelocity b a eb ea) =
      db * ea - da * eb := by
  unfold actionAngleVelocity
  rw [coordinateOmega_rotate]
  simp only [coordinateOmega,
    Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  field_simp [Real.pi_ne_zero, (momentRadius_pos hb).ne']
  ring


/-- This is the inverse of the previously verified free chart, evaluated on real angle lifts. -/
theorem actionAnglePoint_eq_freeUnchart {n : ℕ} (b : StandardPositiveMoments n)
    (a : Fin n → ℝ) (i : Fin n) :
    actionAnglePoint (b.val i : ℝ) (a i) =
      ((standardFreeProduct n).symm (b, fun j => (a j : AddCircle (1 : ℝ)))).val i := rfl

theorem standardActionAngle_line {n : ℕ} (b a db da : Fin n → ℝ)
    (hb : ∀ i, 0 < b i) :
    HasDerivAt (fun t : ℝ => fun i => actionAnglePoint (b i + t * db i) (a i + t * da i))
      (fun i => actionAngleVelocity (b i) (a i) (db i) (da i)) 0 :=
  hasDerivAt_pi.mpr (fun i => actionAnglePoint_line (hb i) _ _ _)

/-- The standard form evaluated on the two realized tangent vectors is the
sum of moment-angle wedge products, with angles normalized to period one. -/
theorem standardOmega_actionAngle {n : ℕ} (b a db da eb ea : Fin n → ℝ)
    (hb : ∀ i, 0 < b i) :
    standardOmega (fun i => actionAngleVelocity (b i) (a i) (db i) (da i))
        (fun i => actionAngleVelocity (b i) (a i) (eb i) (ea i)) =
      ∑ i, (db i * ea i - da i * eb i) := by
  unfold standardOmega
  exact Finset.sum_congr rfl (fun i _ => coordinateOmega_actionAngle (hb i) _ _ _ _ _)

end CannasHarness.NativeDelzant
