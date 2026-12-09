import CannasHarness.NativeFiniteTorus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.Ring

noncomputable section
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.NativeDelzant

/-- The actual coordinatewise rotation by the period-one additive torus. -/
def coordinateRotation {n : ℕ} (q : NativeTorus n) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i => (AddCircle.toCircle (q i) : ℂ) * z i

theorem coordinateRotation_zero {n : ℕ} (z : Fin n → ℂ) :
    coordinateRotation 0 z = z := by
  funext i
  simp [coordinateRotation]

theorem coordinateRotation_add {n : ℕ} (p q : NativeTorus n) (z : Fin n → ℂ) :
    coordinateRotation (p + q) z = coordinateRotation p (coordinateRotation q z) := by
  funext i
  simp [coordinateRotation, AddCircle.toCircle_add, mul_assoc]

theorem coordinateRotation_continuous (n : ℕ) :
    Continuous (fun p : NativeTorus n × (Fin n → ℂ) => coordinateRotation p.1 p.2) := by
  apply continuous_pi
  intro i
  let Dom := NativeTorus n × (Fin n → ℂ)
  have hc : Continuous (fun p : Dom => (unitAddCirclePhase (p.1 i) : ℂ)) :=
    (continuous_subtype_val.comp (unitAddCirclePhase.continuous.comp
      ((continuous_apply i).comp (continuous_fst : Continuous (Prod.fst : Dom → NativeTorus n)))))
  have hz : Continuous (fun p : Dom => p.2 i) :=
    (continuous_apply i).comp (continuous_snd : Continuous (Prod.snd : Dom → (Fin n → ℂ)))
  have hh : Continuous (fun p : Dom => (unitAddCirclePhase (p.1 i) : ℂ) * p.2 i) := hc.mul hz
  simpa only [coordinateRotation, unitAddCirclePhase, AddCircle.homeomorphCircle_apply] using hh

/-- Symplectic form on a single complex coordinate, oriented by dx ∧ dy. -/
def coordinateOmega (u v : ℂ) : ℝ := u.re * v.im - u.im * v.re

/-- Hamiltonian for the real lift of a period-one circle, with sign convention
`i_X ω = -dH`. The (2π) factor appears in the lifted velocity. -/
def coordinateEnergy (a : ℝ) (z : ℂ) : ℝ := (Real.pi * a) * Complex.normSq z

theorem coordinateEnergy_line (a : ℝ) (z v : ℂ) :
    HasDerivAt (fun t : ℝ => coordinateEnergy a (z + t • v))
      (2 * Real.pi * a * (z.re * v.re + z.im * v.im)) 0 := by
  have hr : HasDerivAt (fun t : ℝ => z.re + t * v.re) v.re 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.re).const_add z.re
  have hi : HasDerivAt (fun t : ℝ => z.im + t * v.im) v.im 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v.im).const_add z.im
  have hfun : (fun t : ℝ => coordinateEnergy a (z + t • v)) =
      (fun t : ℝ => (Real.pi * a) * ((z.re + t * v.re) * (z.re + t * v.re) +
        (z.im + t * v.im) * (z.im + t * v.im))) := by
    funext t
    simp [coordinateEnergy, Complex.normSq_apply]
  have hval : (Real.pi * a) *
      (v.re * (z.re + 0 * v.re) + (z.re + 0 * v.re) * v.re +
       (v.im * (z.im + 0 * v.im) + (z.im + 0 * v.im) * v.im)) =
      2 * Real.pi * a * (z.re * v.re + z.im * v.im) := by ring
  rw [hfun, ← hval]
  exact ((hr.mul hr).add (hi.mul hi)).const_mul (Real.pi * a)

/-- Actual tangent velocity of the lifted one-parameter coordinate action. -/
theorem coordinateRotation_velocity {n : ℕ} (a : Fin n → ℝ) (z : Fin n → ℂ) (i : Fin n) :
    HasDerivAt (fun t : ℝ => coordinateRotation
        (fun j => ((t * a j : ℝ) : AddCircle (1 : ℝ))) z i)
      (((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I * z i) 0 := by
  let k : ℂ := ((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I
  have h : HasDerivAt (fun t : ℝ => (t : ℂ) * k) k 0 := by
    simpa using (Complex.ofRealCLM.hasDerivAt.mul_const k :
      HasDerivAt (fun t : ℝ => Complex.ofRealCLM t * k) (Complex.ofRealCLM 1 * k) 0)
  have heq : (fun t : ℝ => coordinateRotation
       (fun j => ((t * a j : ℝ) : AddCircle (1 : ℝ))) z i) =
      (fun t : ℝ => Complex.exp ((t : ℂ) * k) * z i) := by
    funext t
    unfold coordinateRotation
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, div_one]
    congr 2
    dsimp [k]
    push_cast
    ring
  rw [heq]
  simpa [k] using h.cexp.mul_const (z i)

/-- The realized velocity and directional derivative satisfy Hamilton's
identity coordinate by coordinate for the stated contraction sign. -/
theorem coordinateRotation_hamiltonianLine {n : ℕ} (a : Fin n → ℝ) (z : Fin n → ℂ)
    (i : Fin n) (v : ℂ) :
    HasDerivAt (fun t : ℝ => coordinateEnergy (a i) (z i + t • v))
      (-coordinateOmega (((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I * z i) v) 0 := by
  convert coordinateEnergy_line (a i) (z i) v using 1
  simp [coordinateOmega, Complex.mul_re, Complex.mul_im]
  ring

/-- The actual finite-dimensional moment coordinates and the standard form. -/
def standardMoment {n : ℕ} (z : Fin n → ℂ) : Fin n → ℝ :=
  fun i => Real.pi * Complex.normSq (z i)

def standardOmega {n : ℕ} (u v : Fin n → ℂ) : ℝ :=
  ∑ i, coordinateOmega (u i) (v i)

def standardRotationVelocity {n : ℕ} (a : Fin n → ℝ) (z : Fin n → ℂ) : Fin n → ℂ :=
  fun i => (((2 * Real.pi * a i : ℝ) : ℂ) * Complex.I * z i)

theorem standardRotationVelocity_actual {n : ℕ} (a : Fin n → ℝ) (z : Fin n → ℂ) :
    HasDerivAt (fun t : ℝ => coordinateRotation
      (fun i => ((t * a i : ℝ) : AddCircle (1 : ℝ))) z) (standardRotationVelocity a z) 0 :=
  hasDerivAt_pi.mpr (coordinateRotation_velocity a z)

theorem coordinateOmega_rotate (c : Circle) (u v : ℂ) :
    coordinateOmega ((c : ℂ) * u) ((c : ℂ) * v) = coordinateOmega u v := by
  calc
    _ = Complex.normSq (c : ℂ) * coordinateOmega u v := by
      simp only [coordinateOmega, Complex.mul_re, Complex.mul_im, Complex.normSq_apply]
      ring
    _ = _ := by rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow, one_mul]

theorem standardOmega_invariant {n : ℕ} (q : NativeTorus n) (u v : Fin n → ℂ) :
    standardOmega (coordinateRotation q u) (coordinateRotation q v) = standardOmega u v := by
  unfold standardOmega coordinateRotation
  exact Finset.sum_congr rfl (fun i _ => coordinateOmega_rotate (AddCircle.toCircle (q i)) (u i) (v i))

theorem standardMoment_invariant {n : ℕ} (q : NativeTorus n) (z : Fin n → ℂ) :
    standardMoment (coordinateRotation q z) = standardMoment z := by
  funext i
  simp only [standardMoment, coordinateRotation, Complex.normSq_eq_norm_sq,
    norm_mul, Circle.norm_coe, one_mul]

/-- Finite sum of the actual moment coordinates, paired with the lifted
one-parameter direction; the convention is contraction equals minus dH. -/
theorem standardMoment_hamiltonianLine {n : ℕ} (a : Fin n → ℝ) (z v : Fin n → ℂ) :
    HasDerivAt (fun t : ℝ => ∑ i, a i * standardMoment (z + t • v) i)
      (-standardOmega (standardRotationVelocity a z) v) 0 := by
  have hfun : (fun t : ℝ => ∑ i, a i * standardMoment (z + t • v) i) =
      (fun t : ℝ => ∑ i, coordinateEnergy (a i) (z i + t • v i)) := by
    funext t
    apply Finset.sum_congr rfl
    intro i _
    change a i * (Real.pi * Complex.normSq (z i + t • v i)) =
      Real.pi * a i * Complex.normSq (z i + t • v i)
    ring
  rw [hfun, standardOmega, ← Finset.sum_neg_distrib]
  exact HasDerivAt.fun_sum (fun i _ => coordinateRotation_hamiltonianLine a z i (v i))

end CannasHarness.NativeDelzant
