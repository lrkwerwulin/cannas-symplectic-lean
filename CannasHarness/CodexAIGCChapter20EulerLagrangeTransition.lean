import CannasHarness.CodexAIGCChapter20DynamicsLocalization
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.FDeriv.CompCLM

/-! # Euler–Lagrange residual under coordinate transition
Cannas da Silva §20.3, Theorem 20.10, PDF 131:b004; the
change-of-chart calculation needed for its all-charts formulation. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Filter Set
open scoped ContDiff Topology

namespace CannasHarness.Smooth.Ch20Bundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate Lagrangian changed by the actual tangent map of ψ. -/
def transitionLagrangian (ψ : E → E) (L : E × E → ℝ) (z : E × E) : ℝ :=
  L (ψ z.1, fderiv ℝ ψ z.1 z.2)

/-- The true time-dependent velocity covector in a coordinate model. -/
def timeMomentum (L : E × E → ℝ) (x v : ℝ → E) (s : ℝ) : E →L[ℝ] ℝ :=
  fderiv ℝ (fun w ↦ L (x s,w)) (v s)

/-- Pointwise Euler–Lagrange residual at an interior time. -/
def eulerResidual (L : E × E → ℝ) (x v : ℝ → E) (t : ℝ) (u : E) : ℝ :=
  positionDerivative L (x t) (v t) u - deriv (fun s ↦ timeMomentum L x v s u) t

private theorem fderiv_pair_split (L : E × E → ℝ) (x v u w : E)
    (h : DifferentiableAt ℝ L (x,v)) :
    fderiv ℝ L (x,v) (u,w) =
      positionDerivative L x v u + fderiv ℝ (fun z ↦ L (x,z)) v w := by
  have ha : HasFDerivAt (fun y : E ↦ (y,v)) ((ContinuousLinearMap.id ℝ E).prod 0) x :=
    (hasFDerivAt_id x).prodMk (hasFDerivAt_const v x)
  have hb : HasFDerivAt (fun w : E ↦ (x,w)) ((0 : E →L[ℝ] E).prod (ContinuousLinearMap.id ℝ E)) v :=
    (hasFDerivAt_const x v).prodMk (hasFDerivAt_id v)
  have hx := h.hasFDerivAt.comp x ha
  have hv := h.hasFDerivAt.comp v hb
  have hx' := congrArg (fun A : E →L[ℝ] ℝ ↦ A u) hx.fderiv
  have hv' := congrArg (fun A : E →L[ℝ] ℝ ↦ A w) hv.fderiv
  change positionDerivative L x v u = fderiv ℝ L (x,v) (u,0) at hx'
  change fderiv ℝ (fun z ↦ L (x,z)) v w = fderiv ℝ L (x,v) (0,w) at hv'
  rw [hx', hv', ← map_add]
  congr 1
  simp

private theorem timeMomentum_transition (ψ : E → E) (L : E × E → ℝ)
    (x v : ℝ → E) (s : ℝ)
    (h : DifferentiableAt ℝ L (ψ (x s), fderiv ℝ ψ (x s) (v s))) :
    timeMomentum (transitionLagrangian ψ L) x v s =
      (timeMomentum L (ψ ∘ x) (fun r ↦ fderiv ℝ ψ (x r) (v r)) s).comp
        (fderiv ℝ ψ (x s)) := by
  let A := fderiv ℝ ψ (x s)
  have hG : HasFDerivAt (fun w ↦ L (ψ (x s), w))
      (fderiv ℝ (fun w ↦ L (ψ (x s), w)) (A (v s))) (A (v s)) :=
    (h.comp (A (v s)) ((differentiable_const _).prodMk differentiable_id).differentiableAt)
      |>.hasFDerivAt
  exact (hG.comp (v s) A.hasFDerivAt).fderiv

/-- Exact cotangent transformation of the Euler–Lagrange residual.
The terms involving the second derivative of the chart transition
cancel by symmetry of the true second Fréchet derivative. -/
theorem eulerResidual_transition (ψ : E → E) (L : E × E → ℝ)
    (x v : ℝ → E) (t : ℝ) (u : E)
    (hψ : ContDiffAt ℝ ∞ ψ (x t)) (hx : HasDerivAt x (v t) t)
    (hL : ∀ᶠ s in nhds t, DifferentiableAt ℝ L (ψ (x s), fderiv ℝ ψ (x s) (v s)))
    (hP : DifferentiableAt ℝ
      (timeMomentum L (ψ ∘ x) (fun s ↦ fderiv ℝ ψ (x s) (v s))) t) :
    eulerResidual (transitionLagrangian ψ L) x v t u =
      eulerResidual L (ψ ∘ x) (fun s ↦ fderiv ℝ ψ (x s) (v s)) t (fderiv ℝ ψ (x t) u) := by
  let y := ψ ∘ x
  let w := fun s ↦ fderiv ℝ ψ (x s) (v s)
  let P := timeMomentum L y w
  let A := fderiv ℝ ψ (x t)
  let B := fderiv ℝ (fderiv ℝ ψ) (x t)
  have hL₀ : DifferentiableAt ℝ L (y t, w t) := hL.self_of_nhds
  have hA : HasFDerivAt ψ A (x t) := (hψ.differentiableAt (by simp)).hasFDerivAt
  have hn : (1 : ℕ∞ω) + 1 ≤ ∞ := by norm_num; exact WithTop.coe_le_coe.mpr le_top
  have hB : HasFDerivAt (fderiv ℝ ψ) B (x t) :=
    ((hψ.fderiv_right hn).differentiableAt one_ne_zero).hasFDerivAt
  have hpos := (hL₀.hasFDerivAt.comp (x t)
    (hA.prodMk (hB.clm_apply (hasFDerivAt_const (v t) (x t))))).fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add] at hpos
  change positionDerivative (transitionLagrangian ψ L) (x t) (v t) =
    (fderiv ℝ L (y t,w t)).comp (A.prod (B.flip (v t))) at hpos
  have hpos' : positionDerivative (transitionLagrangian ψ L) (x t) (v t) u =
      positionDerivative L (y t) (w t) (A u) + P t (B u (v t)) := by
    rw [hpos]
    exact fderiv_pair_split L (y t) (w t) (A u) (B u (v t)) hL₀
  have hvel := (hB.comp_hasDerivAt t hx).clm_apply (hasDerivAt_const t u)
  have htime := (hP.hasDerivAt.clm_apply hvel).deriv
  have heq : (fun s ↦ timeMomentum (transitionLagrangian ψ L) x v s u) =ᶠ[nhds t]
      fun s ↦ P s (fderiv ℝ ψ (x s) u) := by
    filter_upwards [hL] with s hs
    exact congrArg (fun A' : E →L[ℝ] ℝ ↦ A' u) (timeMomentum_transition ψ L x v s hs)
  have htime' : deriv (fun s ↦ timeMomentum (transitionLagrangian ψ L) x v s u) t =
      deriv P t (A u) + P t (B (v t) u) := by
    rw [heq.deriv_eq]
    simpa only [Function.comp_apply, map_zero, add_zero] using htime
  have hP_eval : deriv (fun s ↦ P s (A u)) t = deriv P t (A u) :=
    (hP.hasDerivAt.clm_apply (hasDerivAt_const t (A u))).deriv.trans (by simp [P,y,w])
  have hsym : B u (v t) = B (v t) u :=
    hψ.isSymmSndFDerivAt (by simpa only [minSmoothness_of_isRCLikeNormedField] using
      (ENat.LEInfty.out : (2 : ℕ∞ω) ≤ ∞)) u (v t)
  change positionDerivative (transitionLagrangian ψ L) (x t) (v t) u -
    deriv (fun s ↦ timeMomentum (transitionLagrangian ψ L) x v s u) t =
      positionDerivative L (y t) (w t) (A u) - deriv (fun s ↦ P s (A u)) t
  rw [hpos', htime', hP_eval, hsym]
  ring

#print axioms eulerResidual_transition
end CannasHarness.Smooth.Ch20Bundle
