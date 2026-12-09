import CannasHarness.CodexAIGCChapter18SphericalPendulum
import Mathlib.Analysis.Complex.Circle

/-! # The circle action rotating the actual two-sphere
Cannas da Silva §21.4, PDF 137:b009, rotation and descent component.
Hamiltonian preservation and its generator are not asserted here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Smooth.Ch21SphereRotation

open Ch18Pendulum Metric

/-- Literal rotation of the native unit sphere by a unit complex number. -/
def rotate (g : Circle) (x : Sphere) : Sphere :=
  ⟨WithLp.toLp 2 ![(g : ℂ).re * x.val 0 - (g : ℂ).im * x.val 1,
    (g : ℂ).im * x.val 0 + (g : ℂ).re * x.val 1, x.val 2], by
    change _ ∈ sphere (0 : Ambient) 1
    rw [mem_sphere_zero_iff_norm]
    have hx : ‖x.val‖ = 1 :=
      mem_sphere_zero_iff_norm.mp (show x.val ∈ sphere (0 : Ambient) 1 from x.property)
    have hn := congrArg (fun r : ℝ ↦ r ^ 2) hx
    have hg : Complex.normSq (g : ℂ) = 1 := by
      rw [Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]
    have hgs : (g : ℂ).re ^ 2 + (g : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, pow_two] using hg
    apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn ⊢
    simp only [Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.vecTail, Matrix.vecHead] at *
    rw [← hn]
    change ((g : ℂ).re * x.val 0 - (g : ℂ).im * x.val 1)^2 +
      ((g : ℂ).im * x.val 0 + (g : ℂ).re * x.val 1)^2 + (x.val 2)^2 =
      (x.val 0)^2 + (x.val 1)^2 + (x.val 2)^2
    nlinarith only [congrArg (fun r : ℝ ↦ r * ((x.val 0) ^ 2 + (x.val 1) ^ 2)) hgs]⟩

/-- Real rotations descend to a genuine group action of the actual circle
on the original native sphere, without passing to a coordinate cylinder. -/
@[reducible] def circleAction : MulAction Circle Sphere where
  smul := rotate
  one_smul := by
    intro x
    change rotate 1 x = x
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [rotate]
  mul_smul := by
    intro g h x
    change rotate (g*h) x = rotate g (rotate h x)
    apply Subtype.ext
    ext i
    fin_cases i <;> simp [rotate, Complex.mul_re, Complex.mul_im] <;> try ring

/-- The circle action has the actual angle parametrization used for
the spherical pendulum. -/
theorem rotate_exp (x : Sphere) (t : ℝ) :
    rotate (Circle.exp t) x = rotationOrbit x t := by
  apply Subtype.ext
  ext i
  fin_cases i <;>
    simp [rotate, rotationOrbit, Circle.coe_exp, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

/-- Height is fixed on every orbit, including the fixed poles. -/
theorem rotate_height (g : Circle) (x : Sphere) : (rotate g x).val 2 = x.val 2 := rfl

/-- The printed period of the real-angle family. -/
theorem rotationOrbit_add_two_pi (x : Sphere) (t : ℝ) :
    rotationOrbit x (t + 2 * Real.pi) = rotationOrbit x t := by
  apply Subtype.ext
  ext i
  fin_cases i <;> simp [rotationOrbit, Real.sin_add_two_pi, Real.cos_add_two_pi]

private def horizontal (x : Sphere) : ℂ := ⟨x.val 0, x.val 1⟩

private theorem horizontal_normSq (x : Sphere) :
    Complex.normSq (horizontal x) + (x.val 2)^2 = 1 := by
  have hx : ‖x.val‖ = 1 :=
    mem_sphere_zero_iff_norm.mp (show x.val ∈ sphere (0 : Ambient) 1 from x.property)
  have hn := congrArg (fun r : ℝ ↦ r ^ 2) hx
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at hn
  simp only [Real.norm_eq_abs, sq_abs, one_pow] at hn
  simpa only [horizontal, Complex.normSq_apply, pow_two] using hn

private theorem horizontal_rotate (g : Circle) (x : Sphere) :
    horizontal (rotate g x) = (g : ℂ) * horizontal x := by
  apply Complex.ext <;> simp [horizontal, rotate, Complex.mul_re, Complex.mul_im, add_comm]

/-- The rotation orbit is exactly the parallel of the starting point,
including a singleton at either pole. -/
theorem range_rotate_eq_height (x : Sphere) :
    Set.range (fun g : Circle ↦ rotate g x) = {y : Sphere | y.val 2 = x.val 2} := by
  ext y
  constructor
  · rintro ⟨g, rfl⟩
    exact rotate_height g x
  · intro h
    have hh : y.val 2 = x.val 2 := h
    have hn : Complex.normSq (horizontal y) = Complex.normSq (horizontal x) := by
      have hy := horizontal_normSq y
      have hx := horizontal_normSq x
      rw [hh] at hy
      linarith
    by_cases hx : horizontal x = 0
    · have hy : horizontal y = 0 := Complex.normSq_eq_zero.mp (by rw [hn,hx]; simp)
      refine ⟨1, ?_⟩
      have h₀ : rotate 1 x = x := @one_smul Circle Sphere _ circleAction x
      change rotate 1 x = y
      rw [h₀]
      apply Subtype.ext
      ext i
      fin_cases i
      · exact congrArg Complex.re (hx.trans hy.symm)
      · exact congrArg Complex.im (hx.trans hy.symm)
      · exact hh.symm
    · let z := horizontal y / horizontal x
      have hz : ‖z‖ = 1 := by
        have he : ‖z‖ ^ 2 = 1 ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq]
          rw [show Complex.normSq z = 1 by
            dsimp [z]
            rw [map_div₀, hn, div_self (fun he ↦ hx (Complex.normSq_eq_zero.mp he))]]
          norm_num
        exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp he
      let g : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
      have he : horizontal (rotate g x) = horizontal y := by
        rw [horizontal_rotate]
        exact div_mul_cancel₀ _ hx
      refine ⟨g, ?_⟩
      apply Subtype.ext
      ext i
      fin_cases i
      · exact congrArg Complex.re he
      · exact congrArg Complex.im he
      · exact hh.symm

#print axioms range_rotate_eq_height
#print axioms rotate
#print axioms circleAction
#print axioms rotate_exp
#print axioms rotate_height
#print axioms rotationOrbit_add_two_pi
end CannasHarness.Smooth.Ch21SphereRotation
