import CannasHarness.CodexAIGCChapter30NativeIsolatedFixedTangent
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The actual tangent circle representation is the exponential of
its real infinitesimal generator, with period 2π in radian time. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000

noncomputable section
open scoped Manifold ContDiff Topology
open Set Filter NormedSpace
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
  (a : NativeCircleAction E M) (p : M)

/-- The literal tangent action along the true radian exponential. -/
def circleTangentTime (t : ℝ) : E →L[ℝ] E := a.translateD (Circle.exp t) p

def circleTangentGenerator : E →L[ℝ] E := deriv (circleTangentTime a p) 0

theorem circleTangentTime_zero :
    circleTangentTime a p 0 = 1 := by
  rw [circleTangentTime,Circle.exp_zero,fixedPoint_tangent_unit a p]
  rfl

theorem circleTangentTime_add (hp : p ∈ a.fixedLocus) (s t : ℝ) :
    circleTangentTime a p (s+t) = circleTangentTime a p s * circleTangentTime a p t := by
  unfold circleTangentTime
  rw [Circle.exp_add,fixedPoint_tangent_mul a hp]
  rfl

variable [IsManifold 𝓘(ℝ,E) ∞ M]

theorem circleTangentTime_smooth (hp : p ∈ a.fixedLocus) :
    ContDiff ℝ ∞ (circleTangentTime a p) :=
  contMDiff_iff_contDiff.mp ((fixedPoint_tangent_contMDiff a hp).comp contMDiff_circleExp)

theorem circleTangentTime_hasDerivAt (hp : p ∈ a.fixedLocus) (t : ℝ) :
    HasDerivAt (circleTangentTime a p)
      (circleTangentTime a p t * circleTangentGenerator a p) t := by
  let P := circleTangentTime a p
  let A := circleTangentGenerator a p
  have h0 : HasDerivAt P A 0 := (circleTangentTime_smooth a p hp).differentiable (by simp) 0 |>.hasDerivAt
  have hd : HasDerivAt (fun s : ℝ => s-t) 1 t := (hasDerivAt_id t).sub_const t
  have ht : HasDerivAt (fun s => P (s-t)) A t := by
    have H := h0.scomp_of_eq t hd (sub_self t).symm
    simpa [Function.comp_def] using H
  have h1 := ht.const_mul (P t)
  have he : (fun s => P t * P (s-t)) = P := by
    funext s
    rw [← circleTangentTime_add a p hp]
    congr 1
    ring
  rw [he] at h1
  exact h1

/-- The kernel of the literal infinitesimal generator consists exactly
of vectors fixed by every element of the actual circle. -/
theorem circleCommonFixedTangent_eq_generator_ker (hp : p ∈ a.fixedLocus) :
    circleCommonFixedTangent a p = (circleTangentGenerator a p).ker := by
  ext v
  change (∀ g : Circle, a.translateD g p v = v) ↔ circleTangentGenerator a p v = 0
  let P := circleTangentTime a p
  let A := circleTangentGenerator a p
  have hd (t : ℝ) : HasDerivAt (fun s => P s v) ((P t) (A v)) t := by
    have H := (circleTangentTime_hasDerivAt a p hp t).clm_apply (hasDerivAt_const t v)
    simpa using H
  refine ⟨?_,?_⟩
  · intro h
    have he : (fun s => P s v) = fun _ : ℝ => v := funext fun s => h (Circle.exp s)
    have H := (hd 0).deriv
    rw [he,deriv_const] at H
    change 0 = circleTangentTime a p 0 (A v) at H
    rw [circleTangentTime_zero a p] at H
    exact H.symm
  · intro h g
    obtain ⟨t,rfl⟩ := Circle.exp_surjective g
    change P t v = v
    have he (s : ℝ) : deriv (fun r => P r v) s = 0 := by
      rw [(hd s).deriv,show A v = 0 from h,map_zero]
    have H := is_const_of_deriv_eq_zero (fun t => (hd t).differentiableAt) he t 0
    simpa [P,circleTangentTime_zero a p] using H

variable [CompleteSpace E]

/-- The literal tangent representation is the standard Banach-algebra
exponential of its generator under the actual circle parametrization. -/
theorem circleTangentTime_eq_exp (hp : p ∈ a.fixedLocus) (t : ℝ) :
    circleTangentTime a p t = NormedSpace.exp (t • circleTangentGenerator a p) := by
  let P := circleTangentTime a p
  let A := circleTangentGenerator a p
  let Q := fun t : ℝ => NormedSpace.exp (t • A)
  have hD (s : ℝ) : HasDerivAt (fun r => Q (-r)) (-(A * Q (-s))) s := by
    have H := (hasDerivAt_exp_smul_const' A (-s)).scomp s (hasDerivAt_id s).neg
    simpa [Q,Function.comp_def] using H
  have hZ (s : ℝ) : HasDerivAt (fun r => P r * Q (-r)) 0 s := by
    have H := (circleTangentTime_hasDerivAt a p hp s).mul (hD s)
    change HasDerivAt (fun r => P r * Q (-r))
      ((P s * A) * Q (-s) + P s * (-(A * Q (-s)))) s at H
    rw [mul_neg,mul_assoc,add_neg_cancel] at H
    exact H
  have hC := is_const_of_deriv_eq_zero (fun s => (hZ s).differentiableAt)
    (fun s => (hZ s).deriv) t 0
  have h1 : P t * Q (-t) = 1 := by
    simpa [P,Q,circleTangentTime_zero a p] using hC
  have hQ : Q (-t) * Q t = 1 := by
    letI : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    dsimp [Q]
    rw [neg_smul, ← exp_add_of_commute ((Commute.refl (t • A)).neg_left),
        neg_add_cancel,exp_zero]
  change P t = Q t
  calc
    P t = P t * (Q (-t) * Q t) := by rw [hQ,mul_one]
    _ = (P t * Q (-t)) * Q t := (mul_assoc _ _ _).symm
    _ = Q t := by rw [h1,one_mul]

theorem circleTangentGenerator_radian_period (hp : p ∈ a.fixedLocus) :
    NormedSpace.exp ((2 * Real.pi) • circleTangentGenerator a p) = 1 := by
  rw [← circleTangentTime_eq_exp a p hp,circleTangentTime,Circle.exp_two_pi,
    fixedPoint_tangent_unit a p]
  rfl

end CannasHarness.Smooth.NativeCartanExcision
