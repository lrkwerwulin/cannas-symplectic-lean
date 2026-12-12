import CannasHarness.Chapter16CauchyKernel
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-! Genuine radial/angular integration identities for compact smooth
complex-valued data, aimed at the one-variable Cauchy fundamental solution. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch16PolarWirtinger
open Ch16CauchyKernel

def unitCircle (t : ℝ) : ℂ := circleMap 0 1 t

def polarPoint (r t : ℝ) : ℂ := (r : ℂ) * unitCircle t

theorem unitCircle_norm (t : ℝ) : ‖unitCircle t‖ = 1 := by
  simp [unitCircle]

theorem unitCircle_ne_zero (t : ℝ) : unitCircle t ≠ 0 := by
  intro h
  have := unitCircle_norm t
  simp [h] at this

theorem polarPoint_norm (r t : ℝ) : ‖polarPoint r t‖ = |r| := by
  simp [polarPoint, unitCircle_norm]

theorem unitCircle_hasDerivAt (t : ℝ) :
    HasDerivAt unitCircle (unitCircle t * Complex.I) t :=
  hasDerivAt_circleMap 0 1 t

theorem polarPoint_hasDerivAt_radial (r t : ℝ) :
    HasDerivAt (fun s : ℝ => polarPoint s t) (unitCircle t) r := by
  simpa [polarPoint] using (Complex.ofRealCLM.hasDerivAt (x := r)).mul_const (unitCircle t)

theorem polarPoint_hasDerivAt_angular (r t : ℝ) :
    HasDerivAt (polarPoint r) ((r : ℂ) * (unitCircle t * Complex.I)) t :=
  (unitCircle_hasDerivAt t).const_mul (r : ℂ)

private theorem real_linear_complex_coordinates (D : ℂ →L[ℝ] ℂ) (z : ℂ) :
    D z = (z.re : ℂ) * D 1 + (z.im : ℂ) * D Complex.I := by
  calc
    D z = D (z.re • (1 : ℂ) + z.im • Complex.I) := by
      congr 1
      simp [Complex.real_smul]
    _ = _ := by rw [D.map_add, D.map_smul, D.map_smul]; rfl

/-- Rotation of the actual real Wirtinger coefficient; no complex
linearity of the data derivative is imposed. -/
theorem wirtinger_rotation (D : ℂ →L[ℝ] ℂ) (t : ℝ) :
    (unitCircle t)⁻¹ * (D 1 + Complex.I * D Complex.I) =
      D (unitCircle t) + Complex.I * D (unitCircle t * Complex.I) := by
  have hn : (unitCircle t).re ^ 2 + (unitCircle t).im ^ 2 = 1 := by
    have h := Complex.sq_norm (unitCircle t)
    rw [unitCircle_norm] at h
    simpa [Complex.normSq_apply,pow_two] using h.symm
  have hi : (unitCircle t)⁻¹ = (unitCircle t).re - (unitCircle t).im * Complex.I := by
    apply inv_eq_of_mul_eq_one_right
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith [hn]
  rw [hi,real_linear_complex_coordinates D (unitCircle t),
    real_linear_complex_coordinates D (unitCircle t * Complex.I)]
  simp only [Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one]
  push_cast
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Exact cancellation of the Cauchy singularity by the true polar
Jacobian for positive radius. -/
theorem kernel_polar_identity (D : ℂ →L[ℝ] ℂ) {r : ℝ} (hr : r ≠ 0) (t : ℝ) :
    (r : ℂ) * (cauchyKernel (polarPoint r t) * dbarDerivative D) =
      (1 / (2 * (Real.pi : ℂ))) *
        (D (unitCircle t) + Complex.I * D (unitCircle t * Complex.I)) := by
  rw [← wirtinger_rotation D t,dbarDerivative_apply]
  unfold cauchyKernel polarPoint
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  field_simp

#print axioms wirtinger_rotation
#print axioms kernel_polar_identity
end CannasHarness.Smooth.Ch16PolarWirtinger
