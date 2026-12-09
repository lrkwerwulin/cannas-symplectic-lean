import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-! Cannas, Homework 17(6), p.139/PDF147:b003. The scalar
operation is the actual Fréchet-dual formula. In this core module
the bracket is a given continuous bilinear operation on the
cotangent; finite Lie algebra transport and the Jacobi verification
are separate modules. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff

namespace CannasHarness.Smooth.Ch22LiePoissonCore

abbrev Cotangent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] ℝ

abbrev Bracket (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  Cotangent E →L[ℝ] Cotangent E →L[ℝ] Cotangent E

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Evaluate the cotangent bracket of the two actual derivatives at the dual point. -/
def poisson (B : Bracket E) (f g : E → ℝ) (x : E) : ℝ :=
  B (fderiv ℝ f x) (fderiv ℝ g x) x

/-- The scalar bracket closes on smooth functions. -/
theorem poisson_smooth (B : Bracket E) {f g : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ (poisson B f g) := by
  have hF : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  have hG : ContDiff ℝ ∞ (fderiv ℝ g) := hg.fderiv_right (by simp)
  let A : Cotangent E →L[ℝ] (Cotangent E →L[ℝ] Cotangent E) := B
  have hA : ContDiff ℝ ∞ (A : Cotangent E → (Cotangent E →L[ℝ] Cotangent E)) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (n := ∞) (E := Cotangent E)
      (F := Cotangent E →L[ℝ] Cotangent E) A
  have hBF : ContDiff ℝ ∞ (fun x => A (fderiv ℝ f x)) := hA.comp hF
  exact (hBF.clm_apply hG).clm_apply contDiff_id

/-- Homework 17(6): literal Leibniz rule in the second argument. -/
theorem poisson_mul_right (B : Bracket E) (f : E → ℝ) {g h : E → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (x : E) :
    poisson B f (g * h) x = g x * poisson B f h x + h x * poisson B f g x := by
  simp only [poisson, fderiv_mul (hg x) (hh x), map_add, map_smul, _root_.add_apply,
    _root_.smul_apply, smul_eq_mul]

theorem poisson_add_right (B : Bracket E) (f : E → ℝ) {g h : E → ℝ}
    (hg : Differentiable ℝ g) (hh : Differentiable ℝ h) (x : E) :
    poisson B f (g + h) x = poisson B f g x + poisson B f h x := by
  simp only [poisson, fderiv_add (hg x) (hh x), map_add, _root_.add_apply]

theorem poisson_smul_right (B : Bracket E) (f : E → ℝ) {g : E → ℝ}
    (hg : Differentiable ℝ g) (r : ℝ) (x : E) :
    poisson B f (r • g) x = r * poisson B f g x := by
  simp only [poisson, fderiv_const_smul (hg x) r, map_smul, _root_.smul_apply, smul_eq_mul]

theorem poisson_skew (B : Bracket E)
    (hB : ∀ a b, B a b = -B b a) (f g : E → ℝ) (x : E) :
    poisson B f g x = -poisson B g f x := by
  exact congrArg (fun L : Cotangent E => L x) (hB _ _)

theorem poisson_mul_left (B : Bracket E) (hB : ∀ a b, B a b = -B b a)
    {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : E → ℝ) (x : E) :
    poisson B (f * g) h x = f x * poisson B g h x + g x * poisson B f h x := by
  rw [poisson_skew B hB (f * g) h x, poisson_mul_right B h hf hg x,
    poisson_skew B hB h g x, poisson_skew B hB h f x]
  simp only [mul_neg, neg_add_rev, neg_neg, add_comm]

theorem poisson_add_left (B : Bracket E) (hB : ∀ a b, B a b = -B b a)
    {f g : E → ℝ} (hf : Differentiable ℝ f) (hg : Differentiable ℝ g)
    (h : E → ℝ) (x : E) :
    poisson B (f + g) h x = poisson B f h x + poisson B g h x := by
  rw [poisson_skew B hB (f + g) h x, poisson_add_right B h hf hg x,
    poisson_skew B hB h f x, poisson_skew B hB h g x]
  simp only [neg_add_rev, neg_neg, add_comm]

theorem poisson_smul_left (B : Bracket E) (hB : ∀ a b, B a b = -B b a)
    {f : E → ℝ} (hf : Differentiable ℝ f) (r : ℝ) (g : E → ℝ) (x : E) :
    poisson B (r • f) g x = r * poisson B f g x := by
  rw [poisson_skew B hB (r • f) g x, poisson_smul_right B g hf r x,
    poisson_skew B hB g f x, mul_neg, neg_neg]

/-- The bracket of linear functions is precisely the original linear bracket. -/
theorem poisson_linear (B : Bracket E) (a b : Cotangent E) (x : E) :
    poisson B a b x = B a b x := by
  unfold poisson
  rw [a.hasFDerivAt.fderiv, b.hasFDerivAt.fderiv]

end CannasHarness.Smooth.Ch22LiePoissonCore
