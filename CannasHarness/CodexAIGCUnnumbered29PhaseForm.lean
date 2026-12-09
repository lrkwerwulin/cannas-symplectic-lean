import CannasHarness.CodexAIGCUnnumbered29AmbientOrbit
import CannasHarness.CodexAIGCUnnumbered29RealPadding

/-!
# Ambient two-form defect of a varying Delzant phase

Cannas da Silva §29.1, standard real form and moment normalization
`μᵢ = λᵢ − π‖zᵢ‖²`. The defect is an exact moment-derivative pairing.
When both angular velocities belong to the kernel and both original
velocities are tangent to the level moment equations, it vanishes.
-/
set_option autoImplicit false
noncomputable section

namespace CannasHarness.Delzant
open scoped BigOperators
open CannasHarness.Smooth
open ContinuousLinearMap

variable {n d : ℕ}

/-- The ambient derivative in the convention μᵢ=λᵢ−π‖zᵢ‖². -/
theorem ch29AmbientMoment_fderiv_apply (bounds : Fin d → ℝ) (z u : Fin d → ℂ) (i : Fin d) :
    fderiv ℝ (ambientMoment bounds) z u i =
      -2 * Real.pi * ((z i).re * (u i).re + (z i).im * (u i).im) := by
  have hcoord (j : Fin d) : HasFDerivAt (fun q : Fin d → ℂ ↦ ambientMoment bounds q j)
      (-(Real.pi •
        (((Complex.reCLM.comp (ContinuousLinearMap.proj j)).smulRight (2 * (z j).re)) +
         ((Complex.imCLM.comp (ContinuousLinearMap.proj j)).smulRight (2 * (z j).im))))) z := by
    let R : (Fin d → ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.proj j)
    let I : (Fin d → ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.proj j)
    have hr : HasFDerivAt (fun q : Fin d → ℂ ↦ (q j).re) R z := R.hasFDerivAt
    have hi : HasFDerivAt (fun q : Fin d → ℂ ↦ (q j).im) I z := I.hasFDerivAt
    have h := (hasFDerivAt_const (bounds j) z).sub
      (((hr.mul hr).add (hi.mul hi)).const_mul Real.pi)
    have he : (fun q : Fin d → ℂ ↦ ambientMoment bounds q j) =
        fun q ↦ bounds j - Real.pi * ((q j).re * (q j).re + (q j).im * (q j).im) := by
      funext q
      simp [ambientMoment, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    rw [he]
    apply h.congr_fderiv
    apply ContinuousLinearMap.ext
    intro w
    simp [R, I, smul_eq_mul]
    ring
  have hd : DifferentiableAt ℝ (ambientMoment bounds) z :=
    differentiableAt_pi.mpr (fun j ↦ (hcoord j).differentiableAt)
  have h₁ := congrArg (fun F : (Fin d → ℂ) →L[ℝ] ℝ ↦ F u) (fderiv_apply hd i)
  have h₂ := congrArg (fun F : (Fin d → ℂ) →L[ℝ] ℝ ↦ F u) (hcoord i).fderiv
  change fderiv ℝ (fun q ↦ ambientMoment bounds q i) z u =
    fderiv ℝ (ambientMoment bounds) z u i at h₁
  rw [← h₁, h₂]
  simp [smul_eq_mul]
  ring

/-- A tangent velocity after a varying coordinate phase: the fixed
rotation of the original velocity plus its angular velocity at z. -/
def ch29PhaseVelocity (a : Fin d → Circle) (z u : Fin d → ℂ) (α : Fin d → ℝ) :
    Fin d → ℂ :=
  fun i ↦ (a i : ℂ) * (u i + Complex.I * (α i : ℂ) * z i)

private theorem circle_re_sq_add_im_sq (a : Circle) :
    (a : ℂ).re * (a : ℂ).re + (a : ℂ).im * (a : ℂ).im = 1 := by
  rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, Circle.norm_coe, one_pow]

private theorem wedge_mul_circle (a : Circle) (u w : ℂ) :
    ((a : ℂ) * u).re * ((a : ℂ) * w).im -
      ((a : ℂ) * u).im * ((a : ℂ) * w).re = u.re * w.im - u.im * w.re := by
  rw [← one_mul (u.re * w.im - u.im * w.re), ← circle_re_sq_add_im_sq a]
  simp only [Complex.mul_re, Complex.mul_im]
  ring

/-- Exact defect of the standard two-form under a varying torus phase:
it is the pairing of angular velocities with the ambient moment
derivatives. The factor 2π reflects the actual book normalization. -/
theorem ch29PhaseVelocity_stdForm_defect (bounds : Fin d → ℝ)
    (a : Fin d → Circle) (z u w : Fin d → ℂ) (α β : Fin d → ℝ) :
    (2 * Real.pi) *
      (delzantCoordinateStdForm (Fin d) ![ch29PhaseVelocity a z u α, ch29PhaseVelocity a z w β] -
       delzantCoordinateStdForm (Fin d) ![u,w]) =
      ∑ i : Fin d, (α i * fderiv ℝ (ambientMoment bounds) z w i -
        β i * fderiv ℝ (ambientMoment bounds) z u i) := by
  rw [delzantCoordinateStdForm_apply, delzantCoordinateStdForm_apply,
    ← Finset.sum_sub_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
    ch29PhaseVelocity, wedge_mul_circle, ch29AmbientMoment_fderiv_apply]
  simp [Complex.mul_re, Complex.mul_im]
  ring

/-- For a kernel angular velocity the pairing against every actual dual
projection vanishes, by transposing the matrix of integral normals. -/
theorem ch29KernelAngle_pair_dualProjection (v : Fin d → Fin n → ℤ)
    (α : Fin d → ℝ) (x : Fin n → ℝ)
    (hα : ∀ j : Fin n, ∑ i : Fin d, (v i j : ℝ) * α i = 0) :
    ∑ i : Fin d, α i * dualProjection v x i = 0 := by
  simp only [dualProjection, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro j _
  have h : ∑ i : Fin d, α i * (x j * (v i j : ℝ)) =
      x j * (∑ i : Fin d, (v i j : ℝ) * α i) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h, hα, mul_zero]

/-- The actual standard ambient tensor is unchanged by variable phase
velocities with kernel angular derivatives, on directions whose moment
derivatives are tangent to the actual dual image. -/
theorem ch29PhaseVelocity_preserves_stdForm (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ)
    (a : Fin d → Circle) (z u w : Fin d → ℂ) (α β : Fin d → ℝ) (x y : Fin n → ℝ)
    (hα : ∀ j : Fin n, ∑ i : Fin d, (v i j : ℝ) * α i = 0)
    (hβ : ∀ j : Fin n, ∑ i : Fin d, (v i j : ℝ) * β i = 0)
    (hu : fderiv ℝ (ambientMoment bounds) z u = dualProjection v x)
    (hw : fderiv ℝ (ambientMoment bounds) z w = dualProjection v y) :
    delzantCoordinateStdForm (Fin d) ![ch29PhaseVelocity a z u α, ch29PhaseVelocity a z w β] =
      delzantCoordinateStdForm (Fin d) ![u,w] := by
  have h := ch29PhaseVelocity_stdForm_defect bounds a z u w α β
  rw [hu, hw, Finset.sum_sub_distrib, ch29KernelAngle_pair_dualProjection v α y hα,
    ch29KernelAngle_pair_dualProjection v β x hβ, sub_zero] at h
  exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (by positivity : 2 * Real.pi ≠ 0))

/-- Tensor form of phase invariance for two actual parametrizations.
The kernel and level-tangent witnesses may depend on the tested velocity. -/
theorem ch29VariablePhase_fderiv_pullback_eq {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P]
    (v : Fin d → Fin n → ℤ) (bounds : Fin d → ℝ) (a : Fin d → Circle)
    (f g : P → (Fin d → ℂ)) (p : P)
    (h : ∀ u : P, ∃ (α : Fin d → ℝ) (x : Fin n → ℝ),
      (∀ j : Fin n, ∑ i : Fin d, (v i j : ℝ) * α i = 0) ∧
      fderiv ℝ (ambientMoment bounds) (f p) (fderiv ℝ f p u) = dualProjection v x ∧
      fderiv ℝ g p u = ch29PhaseVelocity a (f p) (fderiv ℝ f p u) α) :
    (delzantCoordinateStdForm (Fin d)).compContinuousLinearMap (fderiv ℝ g p) =
      (delzantCoordinateStdForm (Fin d)).compContinuousLinearMap (fderiv ℝ f p) := by
  ext w
  have he (L : P →L[ℝ] (Fin d → ℂ)) :
      (fun i ↦ L (w i)) = ![L (w 0), L (w 1)] := by
    funext i
    fin_cases i <;> rfl
  obtain ⟨α, x, hα, hx, hgu⟩ := h (w 0)
  obtain ⟨β, y, hβ, hy, hgw⟩ := h (w 1)
  change delzantCoordinateStdForm (Fin d) (fun i ↦ fderiv ℝ g p (w i)) =
    delzantCoordinateStdForm (Fin d) (fun i ↦ fderiv ℝ f p (w i))
  rw [he, he, hgu, hgw]
  exact ch29PhaseVelocity_preserves_stdForm v bounds a (f p) _ _ α β x y hα hβ hx hy

#print axioms ch29AmbientMoment_fderiv_apply
#print axioms ch29PhaseVelocity_stdForm_defect
#print axioms ch29PhaseVelocity_preserves_stdForm
#print axioms ch29VariablePhase_fderiv_pullback_eq

end CannasHarness.Delzant
