import CannasHarness.Ch22LiePoissonCore
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.Ring

/-! Cannas Homework 17(7),(8), printed p.139/PDF147:b003.
In the actual finite-dimensional real dual model, expand the
derivative of the scalar bracket. The six Hessian terms cancel
using symmetry of the second Fréchet derivative. The remaining
algebraic expression is the cotangent bracket's cyclic Jacobiator.
It follows, even for a skew bracket without Jacobi, that the
function Jacobiator is skew trilinear and a derivation in every slot. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

noncomputable section
open scoped ContDiff

namespace CannasHarness.Smooth.Ch22LiePoissonJacobi
open Ch22LiePoissonCore

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable (B : Ch22LiePoissonCore.Bracket E)

/-- The actual cyclic expression in the book, with left-nested signs. -/
def jacobiator (f g h : E → ℝ) (x : E) : ℝ :=
  poisson B (poisson B f g) h x + poisson B (poisson B g h) f x +
    poisson B (poisson B h f) g x

/-- No Jacobi hypothesis is needed for the output to be smooth. -/
theorem jacobiator_smooth {f g h : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) :
    ContDiff ℝ ∞ (jacobiator B f g h) := by
  exact ((poisson_smooth B (poisson_smooth B hf hg) hh).add
    (poisson_smooth B (poisson_smooth B hg hh) hf)).add
      (poisson_smooth B (poisson_smooth B hh hf) hg)

theorem jacobiator_cyclic (f g h : E → ℝ) (x : E) :
    jacobiator B g h f x = jacobiator B f g h x := by
  unfold jacobiator
  ring

/-- Product/chain rule for the bracket of two genuine Fréchet derivatives. -/
theorem poisson_fderiv {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (x v : E) :
    fderiv ℝ (poisson B f g) x v =
      B (fderiv ℝ f x) (fderiv ℝ g x) v +
      B (fderiv ℝ f x) (fderiv ℝ (fderiv ℝ g) x v) x +
      B (fderiv ℝ (fderiv ℝ f) x v) (fderiv ℝ g x) x := by
  have hF : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.contDiffAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hG : DifferentiableAt ℝ (fderiv ℝ g) x :=
    (hg.contDiffAt.fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  let A : Cotangent E →L[ℝ] (Cotangent E →L[ℝ] Cotangent E) := B
  have hA : HasFDerivAt (A : Cotangent E → (Cotangent E →L[ℝ] Cotangent E)) A
      (fderiv ℝ f x) :=
    ContinuousLinearMap.hasFDerivAt (𝕜 := ℝ) (E := Cotangent E)
      (F := Cotangent E →L[ℝ] Cotangent E) A
  have hBF : HasFDerivAt (fun y => A (fderiv ℝ f y))
      (A.comp (fderiv ℝ (fderiv ℝ f) x)) x := by
    exact HasFDerivAt.comp (f := fderiv ℝ f)
      (g := (A : Cotangent E → (Cotangent E →L[ℝ] Cotangent E))) (g' := A)
      x hA hF.hasFDerivAt
  have hBoth := (hBF.clm_apply hG.hasFDerivAt).clm_apply (hasFDerivAt_id x)
  change fderiv ℝ (fun y => A (fderiv ℝ f y) (fderiv ℝ g y) (id y)) x v = _
  rw [hBoth.fderiv]
  simp only [_root_.add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.flip_apply, id, add_assoc, A]

section Finite

variable [FiniteDimensional ℝ E]

/-- Real finite-dimensional bidual evaluation: recover a point from a
continuous linear functional on the cotangent space. -/
def dualFunctionalPoint (q : Cotangent E →L[ℝ] ℝ) : E :=
  (Module.evalEquiv ℝ E).symm
    (q.toLinearMap.comp (LinearMap.toContinuousLinearMap :
      Module.Dual ℝ E ≃ₗ[ℝ] Cotangent E).toLinearMap)

theorem eval_dualFunctionalPoint (q : Cotangent E →L[ℝ] ℝ) (a : Cotangent E) :
    a (dualFunctionalPoint q) = q a := by
  exact Module.apply_evalEquiv_symm_apply ℝ E a.toLinearMap _

/-- Direction encoded by evaluation of the chosen second bracket input. -/
def bracketDirection (x : E) (b : Cotangent E) : E :=
  dualFunctionalPoint ((ContinuousLinearMap.apply ℝ ℝ x).comp (B.flip b))

theorem eval_bracketDirection (x : E) (a b : Cotangent E) :
    a (bracketDirection B x b) = B a b x := by
  exact eval_dualFunctionalPoint _ a

/-- A single nested bracket, with its two Hessian correction terms
still visible. No Jacobi premise is used here. -/
theorem poisson_nested (hB : ∀ a b, B a b = -B b a)
    {f g : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (h : E → ℝ) (x : E) :
    poisson B (poisson B f g) h x =
      B (B (fderiv ℝ f x) (fderiv ℝ g x)) (fderiv ℝ h x) x +
      fderiv ℝ (fderiv ℝ f) x (bracketDirection B x (fderiv ℝ h x))
        (bracketDirection B x (fderiv ℝ g x)) -
      fderiv ℝ (fderiv ℝ g) x (bracketDirection B x (fderiv ℝ h x))
        (bracketDirection B x (fderiv ℝ f x)) := by
  let a := fderiv ℝ f x
  let b := fderiv ℝ g x
  let c := fderiv ℝ h x
  let v := bracketDirection B x c
  let Hf := fderiv ℝ (fderiv ℝ f) x
  let Hg := fderiv ℝ (fderiv ℝ g) x
  change B (fderiv ℝ (poisson B f g) x) c x =
    B (B a b) c x + Hf v (bracketDirection B x b) - Hg v (bracketDirection B x a)
  have hD : fderiv ℝ (poisson B f g) x v = B a b v + B a (Hg v) x + B (Hf v) b x :=
    poisson_fderiv B hf hg x v
  have hNeg : B a (Hg v) x = -Hg v (bracketDirection B x a) := by
    rw [hB a (Hg v), _root_.neg_apply, eval_bracketDirection B x (Hg v) a]
  calc
    _ = fderiv ℝ (poisson B f g) x v :=
      (eval_bracketDirection B x (fderiv ℝ (poisson B f g) x) c).symm
    _ = _ := by
      rw [hD, eval_bracketDirection B x (B a b) c, hNeg,
        ← eval_bracketDirection B x (Hf v) b]
      ring

omit [FiniteDimensional ℝ E] in
private theorem hessian_symmetric {f : E → ℝ} (hf : ContDiff ℝ ∞ f) (x u v : E) :
    fderiv ℝ (fderiv ℝ f) x u v = fderiv ℝ (fderiv ℝ f) x v u := by
  have hn : minSmoothness ℝ 2 ≤ (∞ : ℕ∞ω) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)
  exact (hf.contDiffAt.isSymmSndFDerivAt hn).eq u v

/-- The six genuine second-derivative contributions cancel. This is
the exact first-order expression, even before invoking Lie Jacobi. -/
theorem jacobiator_first_order (hB : ∀ a b, B a b = -B b a) {f g h : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (x : E) :
    jacobiator B f g h x =
      B (B (fderiv ℝ f x) (fderiv ℝ g x)) (fderiv ℝ h x) x +
      B (B (fderiv ℝ g x) (fderiv ℝ h x)) (fderiv ℝ f x) x +
      B (B (fderiv ℝ h x) (fderiv ℝ f x)) (fderiv ℝ g x) x := by
  unfold jacobiator
  rw [poisson_nested B hB hf hg h x, poisson_nested B hB hg hh f x,
    poisson_nested B hB hh hf g x]
  rw [hessian_symmetric hf x (bracketDirection B x (fderiv ℝ h x))
      (bracketDirection B x (fderiv ℝ g x)),
    hessian_symmetric hg x (bracketDirection B x (fderiv ℝ h x))
      (bracketDirection B x (fderiv ℝ f x)),
    hessian_symmetric hh x (bracketDirection B x (fderiv ℝ f x))
      (bracketDirection B x (fderiv ℝ g x))]
  ring

theorem jacobiator_swap_first_two (hB : ∀ a b, B a b = -B b a) {f g h : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (x : E) :
    jacobiator B g f h x = -jacobiator B f g h x := by
  rw [jacobiator_first_order B hB hg hf hh x, jacobiator_first_order B hB hf hg hh x]
  have hswap (a b c : Cotangent E) : B (B a b) c x = -B (B b a) c x := by
    simp only [hB a b, map_neg, _root_.neg_apply]
  rw [hswap (fderiv ℝ g x) (fderiv ℝ f x), hswap (fderiv ℝ f x) (fderiv ℝ h x),
    hswap (fderiv ℝ h x) (fderiv ℝ g x)]
  ring

theorem jacobiator_add_first (hB : ∀ a b, B a b = -B b a) {f g h i : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hi : ContDiff ℝ ∞ i) (x : E) :
    jacobiator B (f + g) h i x = jacobiator B f h i x + jacobiator B g h i x := by
  have hfg : ContDiff ℝ ∞ (f + g) := hf.add hg
  rw [jacobiator_first_order B hB hfg hh hi x,
    jacobiator_first_order B hB hf hh hi x, jacobiator_first_order B hB hg hh hi x]
  simp only [fderiv_add (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    map_add, _root_.add_apply]
  ring

theorem jacobiator_smul_first (hB : ∀ a b, B a b = -B b a) {f g h : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (r : ℝ) (x : E) :
    jacobiator B (r • f) g h x = r * jacobiator B f g h x := by
  have hrf : ContDiff ℝ ∞ (r • f) := hf.const_smul r
  rw [jacobiator_first_order B hB hrf hg hh x,
    jacobiator_first_order B hB hf hg hh x]
  simp only [fderiv_const_smul (hf.differentiable (by simp) x) r, map_smul,
    _root_.smul_apply, smul_eq_mul]
  ring

/-- The first-slot derivation law; the other two follow by cyclic rotation. -/
theorem jacobiator_mul_first (hB : ∀ a b, B a b = -B b a) {f g h i : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hi : ContDiff ℝ ∞ i) (x : E) :
    jacobiator B (f * g) h i x = f x * jacobiator B g h i x + g x * jacobiator B f h i x := by
  have hfg : ContDiff ℝ ∞ (f * g) := hf.mul hg
  rw [jacobiator_first_order B hB hfg hh hi x,
    jacobiator_first_order B hB hg hh hi x, jacobiator_first_order B hB hf hh hi x]
  simp only [fderiv_mul (hf.differentiable (by simp) x) (hg.differentiable (by simp) x),
    map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

theorem jacobiator_mul_second (hB : ∀ a b, B a b = -B b a) {f g h i : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hi : ContDiff ℝ ∞ i) (x : E) :
    jacobiator B h (f * g) i x = f x * jacobiator B h g i x + g x * jacobiator B h f i x := by
  rw [← jacobiator_cyclic B h (f * g) i x, jacobiator_mul_first B hB hf hg hi hh x,
    jacobiator_cyclic B h g i x, jacobiator_cyclic B h f i x]

theorem jacobiator_mul_third (hB : ∀ a b, B a b = -B b a) {f g h i : E → ℝ}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h)
    (hi : ContDiff ℝ ∞ i) (x : E) :
    jacobiator B h i (f * g) x = f x * jacobiator B h i g x + g x * jacobiator B h i f x := by
  rw [jacobiator_cyclic B (f * g) h i x, jacobiator_mul_first B hB hf hg hh hi x,
    ← jacobiator_cyclic B g h i x, ← jacobiator_cyclic B f h i x]

/-- The actual vanishing Jacobiator, when the cotangent bracket is a Lie bracket. -/
theorem jacobiator_zero (hB : ∀ a b, B a b = -B b a)
    (hJ : ∀ a b c, B (B a b) c + B (B b c) a + B (B c a) b = 0)
    {f g h : E → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) :
    jacobiator B f g h = 0 := by
  funext x
  rw [jacobiator_first_order B hB hf hg hh x]
  exact congrArg (fun L : Cotangent E => L x) (hJ _ _ _)

end Finite
end CannasHarness.Smooth.Ch22LiePoissonJacobi
