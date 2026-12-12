import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The directional scalar Hessian identity and both directions of the
strict-convexity characterization in the literal Homework 15 (2).
The older coercivity argument is not repeated. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff

namespace CannasHarness.Legendre.Ch20

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem homework15_actual_second_derivative_on_line
    {F : V → ℝ} (hF : ContDiff ℝ ∞ F) (p v : V) (t : ℝ) :
    deriv (deriv (fun s : ℝ => F (p + s • v))) t =
      fderiv ℝ (fderiv ℝ F) (p+t • v) v v := by
  let a := fun s : ℝ => p+s • v
  let g := fun s : ℝ => F (a s)
  let g' := fun s : ℝ => fderiv ℝ F (a s) v
  have ha (s : ℝ) : HasDerivAt a v s := by
    simpa only [a,id_eq,one_smul] using ((hasDerivAt_id s).smul_const v).const_add p
  have hg (s : ℝ) : HasDerivAt g (g' s) s :=
    ((hF.differentiable (by simp) (a s)).hasFDerivAt.comp_hasDerivAt s (ha s))
  have he : deriv g = g' := funext fun s => (hg s).deriv
  have hn : (1 : ℕ∞ω) + 1 ≤ ∞ := by
    norm_num
    exact WithTop.coe_le_coe.mpr le_top
  have hD : Differentiable ℝ (fderiv ℝ F) := (hF.fderiv_right hn).differentiable one_ne_zero
  have hd := (hD (a t)).hasFDerivAt.comp_hasDerivAt t (ha t)
  have hd' : HasDerivAt g' (fderiv ℝ (fderiv ℝ F) (a t) v v) t := by
    simpa only [g',Function.comp_apply,map_zero,add_zero] using hd.clm_apply (hasDerivAt_const t v)
  change deriv (deriv g) t = _
  rw [he]
  exact hd'.deriv

theorem homework15_strictly_convex_on_lines_iff_positive_hessian
    {F : V → ℝ} (hF : ContDiff ℝ ∞ F) :
    (∀ p v : V, v ≠ 0 → ∀ t : ℝ, 0 < deriv (deriv (fun s : ℝ => F (p+s • v))) t) ↔
      (∀ p v : V, v ≠ 0 → 0 < fderiv ℝ (fderiv ℝ F) p v v) := by
  constructor
  · intro h p v hv
    have hh := h p v hv 0
    rw [homework15_actual_second_derivative_on_line hF,zero_smul,add_zero] at hh
    exact hh
  · intro h p v hv t
    rw [homework15_actual_second_derivative_on_line hF]
    exact h (p+t • v) v hv

#print axioms homework15_actual_second_derivative_on_line
#print axioms homework15_strictly_convex_on_lines_iff_positive_hessian
end CannasHarness.Legendre.Ch20
