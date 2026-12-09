import CannasHarness.CodexAIGCLegendre
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Convex.Deriv

/-! # Cannas da Silva §20.2, PDF p.130 b007: the inverse is the minimum point. -/
set_option autoImplicit false
noncomputable section

open Set
open scoped ContDiff

namespace CannasHarness.Legendre

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The actual inverse from Proposition 20.7 is evaluated at the unique global
minimizer of the shifted function. Statement counterpart of PDF p.130 b007. -/
def transformInverseMinimumStatement (F : V → ℝ) : Prop :=
  ∀ e : OpenPartialHomeomorph V (V →L[ℝ] ℝ),
    e.target = stabilitySet F → (∀ p, e p = transform F p) →
    ∀ ℓ ∈ stabilitySet F, ∀ q : V,
      IsMinOn (fun x : V ↦ F x - ℓ x) univ q ↔ q = e.symm ℓ

/-- A critical point has strictly smaller value than every distinct point:
restrict to the affine line, and apply the mean-value theorem twice. -/
theorem hessianPositive_strict_minimum (f : V → ℝ) (hf : HessianPositive f)
    (p q : V) (hp : fderiv ℝ f p = 0) (hq : q ≠ p) : f p < f q := by
  let u := q - p
  let a := fun t : ℝ ↦ p + t • u
  let g := fun t : ℝ ↦ f (a t)
  let g₁ := fun t : ℝ ↦ fderiv ℝ f (a t) u
  have hu : u ≠ 0 := sub_ne_zero.mpr hq
  have ha (t : ℝ) : HasDerivAt a u t := by
    have h := (hasDerivAt_id t).smul_const u
    simpa [a] using h.const_add p
  have hg (t : ℝ) : HasDerivAt g (g₁ t) t :=
    ((hf.1.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t (ha t))
  have hg₁ (t : ℝ) : HasDerivAt g₁ (hessianQuadratic f (a t) u) t := by
    have hn : (1 : WithTop ℕ∞) + 1 ≤ ∞ := by
      norm_num
      exact WithTop.coe_le_coe.mpr le_top
    have hdiff : Differentiable ℝ (fderiv ℝ f) :=
      ((show ContDiff ℝ ∞ f from hf.1).fderiv_right hn).differentiable one_ne_zero
    have hd := (hdiff (a t)).hasFDerivAt.comp_hasDerivAt t (ha t)
    simpa [g₁, hessianQuadratic] using hd.clm_apply (hasDerivAt_const t u)
  have hmono : StrictMono g₁ := strictMono_of_deriv_pos (fun t ↦ by
    rw [(hg₁ t).deriv]
    exact hf.2 (a t) u hu)
  have h₀ : g₁ 0 = 0 := by simp [g₁, a, hp]
  have hmonog : StrictMonoOn g (Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t _ ↦ (hg t).continuousAt.continuousWithinAt)
    intro t ht
    rw [interior_Icc] at ht
    rw [(hg t).deriv, ← h₀]
    exact hmono ht.1
  have h := hmonog (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
    (show (1 : ℝ) ∈ Icc 0 1 by norm_num) (by norm_num : (0 : ℝ) < 1)
  simpa [g, a, u, add_comm p] using h

/-- The inverse-minimum description needs no supplied coercivity theorem:
stability already gives the positive Hessian of the shifted function,
and the actual Legendre inverse is a critical point. -/
theorem transformInverseMinimum (F : V → ℝ) :
    transformInverseMinimumStatement F := by
  intro e he hmap ℓ hℓ q
  let f := fun x : V ↦ F x - ℓ x
  have hstable : IsStable f := hℓ
  have ht : ℓ ∈ e.target := he.symm ▸ hℓ
  have hf (x : V) : fderiv ℝ f x = transform F x - ℓ := by
    change fderiv ℝ (fun y : V ↦ F y - ℓ y) x = fderiv ℝ F x - ℓ
    have hF : DifferentiableAt ℝ F x := by
      have h := (hstable.1.1.differentiable (by simp) x).add ℓ.differentiableAt
      have heq : f + (ℓ : V → ℝ) = F := funext fun y ↦ sub_add_cancel (F y) (ℓ y)
      rwa [heq] at h
    rw [fderiv_fun_sub hF ℓ.differentiableAt, ℓ.fderiv]
  have hx : fderiv ℝ f (e.symm ℓ) = 0 := by
    rw [hf, ← hmap, e.right_inv ht, sub_self]
  have hstrict : ∀ r : V, r ≠ e.symm ℓ → f (e.symm ℓ) < f r :=
    fun r hr ↦ hessianPositive_strict_minimum f hstable.1 _ r hx hr
  constructor
  · intro hq
    by_contra h
    exact (not_lt_of_ge (hq (mem_univ _))) (hstrict q h)
  · rintro rfl
    intro r _
    by_cases hr : r = e.symm ℓ
    · change f (e.symm ℓ) ≤ f r
      rw [hr]
    · exact (hstrict r hr).le

#print axioms transformInverseMinimumStatement
#print axioms hessianPositive_strict_minimum
#print axioms transformInverseMinimum

end CannasHarness.Legendre
