import CannasHarness.CodexAIGCLegendre
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # Linear perturbations preserve the Hessian
Cannas da Silva §20.2, physical PDF 129:b013–b015, printed p. 121. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The printed perturbation by an actual continuous linear covector. -/
def linearPerturbation (F : V → ℝ) (ell : V →L[ℝ] ℝ) : V → ℝ :=
  fun x ↦ F x - ell x

/-- Equality of the actual second Fréchet derivatives, before evaluation
on a repeated tangent vector. -/
theorem secondFDeriv_linearPerturbation (F : V → ℝ) (ell : V →L[ℝ] ℝ)
    (hF : ContDiff ℝ ∞ F) (x : V) :
    fderiv ℝ (fderiv ℝ (linearPerturbation F ell)) x =
      fderiv ℝ (fderiv ℝ F) x := by
  have hfirst : fderiv ℝ (linearPerturbation F ell) = fun y ↦ fderiv ℝ F y - ell := by
    funext y
    unfold linearPerturbation
    rw [fderiv_fun_sub (hF.differentiable (by simp) y) ell.differentiableAt, ell.fderiv]
  have hdiff : DifferentiableAt ℝ (fderiv ℝ F) x :=
    (hF.fderiv_right (by norm_num; exact WithTop.coe_le_coe.mpr le_top : (1 : ℕ∞ω) + 1 ≤ ∞)).differentiable one_ne_zero x
  rw [hfirst, (hdiff.hasFDerivAt.sub_const ell).fderiv]

/-- The quadratic Hessians in the source agree at every displacement. -/
theorem hessianQuadratic_linearPerturbation (F : V → ℝ) (ell : V →L[ℝ] ℝ)
    (hF : ContDiff ℝ ∞ F) (x u : V) :
    hessianQuadratic (linearPerturbation F ell) x u = hessianQuadratic F x u := by
  unfold hessianQuadratic
  rw [secondFDeriv_linearPerturbation F ell hF]

/-- Strict convexity in the book's positive-Hessian sense is unchanged. -/
theorem hessianPositive_linearPerturbation_iff (F : V → ℝ) (ell : V →L[ℝ] ℝ) :
    HessianPositive (linearPerturbation F ell) ↔ HessianPositive F := by
  constructor
  · rintro ⟨hs, hp⟩
    have hF : ContDiff ℝ ∞ F := by
      convert hs.add ell.contDiff using 1
      funext y
      exact (sub_add_cancel (F y) (ell y)).symm
    refine ⟨hF, fun x u hu ↦ ?_⟩
    rw [← hessianQuadratic_linearPerturbation F ell hF]
    exact hp x u hu
  · rintro ⟨hs, hp⟩
    refine ⟨hs.sub ell.contDiff, fun x u hu ↦ ?_⟩
    rw [hessianQuadratic_linearPerturbation F ell hs]
    exact hp x u hu

#print axioms linearPerturbation
#print axioms secondFDeriv_linearPerturbation
#print axioms hessianQuadratic_linearPerturbation
#print axioms hessianPositive_linearPerturbation_iff
end CannasHarness.Legendre.Ch20
