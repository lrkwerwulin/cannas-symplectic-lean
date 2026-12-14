import CannasHarness.Chapter21ActualRealGLInfinitesimal
import Mathlib.Analysis.Calculus.MeanValue

/-!
Cannas da Silva §22.1, p142 b001–b002: infinitesimal coadjoint
equivariance extends along an actual exponential clock. This is the
one-parameter step toward the converse in the printed connected-group
criterion, here on the actual finite real matrix GL(n). No integration
over a general Lie group or connected-component calculation is assumed.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section
open Function
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

namespace CannasHarness.Chapter22ActualGLCoadjointExponentialEquivariance
open Chapter21ActualRealMatrixAdjoint Chapter21ActualRealGLLieGroup
  Chapter21ActualRealGLCoadjointTrace Chapter21ActualRealGLRepresentations
  Chapter21ActualRealGLInfinitesimal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ
local notation "D" => M →L[ℝ] ℝ
local notation "IM" => 𝓘(ℝ,M)
local notation "ID" => 𝓘(ℝ,D)
local notation "IR" => 𝓘(ℝ,ℝ)
attribute [local instance] nativeGLChartedSpace nativeGL_isManifold

private theorem actualCoadjointGenerator_neg (X : M) :
    nativeGLCoAdGenerator (-X) = -nativeGLCoAdGenerator X := by
  ext ξ Y
  change -ξ ((-X) * Y - Y * (-X)) = -(-ξ (X * Y - Y * X))
  have h : (-X) * Y - Y * (-X) = -(X * Y - Y * X) := by
    rw [neg_mul, mul_neg, neg_sub_neg, neg_sub]
  rw [h, map_neg]

private theorem actualGLExp_neg_left (X : M) (t : ℝ) :
    glExp (-X) t = (glExp X t)⁻¹ := by
  apply Units.ext
  rfl

private theorem actualGLCoadjoint_cancel_clock (X : M) (t : ℝ) (ξ : D) :
    literalGLCoadjoint (glExp X t) (literalGLCoadjoint (glExp (-X) t) ξ) = ξ := by
  change (literalGLCoadjoint (glExp X t) * literalGLCoadjoint (glExp (-X) t)) ξ = ξ
  rw [← actualGLCoadjoint_mul, actualGLExp_neg_left, mul_inv_cancel, actualGLCoadjoint_one]
  rfl

variable {P : Type*} [MulAction (GL ι ℝ) P]

/-- Translation of the genuine exponential clock moves the identity
velocity law to every time and does not use equivariance of the value map. -/
theorem actualOrbitCoadjointDeriv_allTime (μ : P → D)
    (h₀ : ∀ (X : M) (p : P),
      HasDerivAt (fun t : ℝ => μ (glExp X t • p)) (nativeGLCoAdGenerator X (μ p)) 0)
    (X : M) (p : P) (t : ℝ) :
    HasDerivAt (fun s : ℝ => μ (glExp X s • p))
      (nativeGLCoAdGenerator X (μ (glExp X t • p))) t := by
  let q := glExp X t • p
  have hs : HasDerivAt (fun s : ℝ => s - t) 1 t := (hasDerivAt_id t).sub_const t
  have hh := (h₀ X q).scomp_of_eq t hs (show (0 : ℝ) = t - t by simp)
  have hfun : (fun s : ℝ => μ (glExp X s • q)) ∘ (fun s : ℝ => s - t) =
      (fun s : ℝ => μ (glExp X s • p)) := by
    funext s
    change μ (glExp X (s - t) • (glExp X t • p)) = μ (glExp X s • p)
    rw [← mul_smul, ← glExp_add, sub_add_cancel]
  simpa only [hfun, one_smul, q] using hh

/-- Rotating into the inverse coadjoint frame gives derivative zero.
The sign here is the genuine inverse-dual sign on the actual matrix GL. -/
theorem actualInverseCoadjointOrbitDeriv_zero (μ : P → D)
    (h₀ : ∀ (X : M) (p : P),
      HasDerivAt (fun t : ℝ => μ (glExp X t • p)) (nativeGLCoAdGenerator X (μ p)) 0)
    (X : M) (p : P) (t : ℝ) :
    HasDerivAt (fun s : ℝ => literalGLCoadjoint (glExp (-X) s) (μ (glExp X s • p))) 0 t := by
  have hh :=
    (nativeGLCoadjoint_exp_hasDerivAt (-X) t).clm_apply
      (actualOrbitCoadjointDeriv_allTime μ h₀ X p t)
  change HasDerivAt (fun s : ℝ => literalGLCoadjoint (glExp (-X) s) (μ (glExp X s • p)))
    (literalGLCoadjoint (glExp (-X) t) (nativeGLCoAdGenerator (-X) (μ (glExp X t • p))) +
      literalGLCoadjoint (glExp (-X) t) (nativeGLCoAdGenerator X (μ (glExp X t • p)))) t at hh
  rw [actualCoadjointGenerator_neg, neg_apply, map_neg, neg_add_cancel] at hh
  exact hh

/-- Initial infinitesimal equivariance implies true all-time equivariance
for each exact exponential element, on the same given action. -/
theorem actualGL_exp_equivariance_of_infinitesimal (μ : P → D)
    (h₀ : ∀ (X : M) (p : P),
      HasDerivAt (fun t : ℝ => μ (glExp X t • p)) (nativeGLCoAdGenerator X (μ p)) 0)
    (X : M) (p : P) (t : ℝ) :
    μ (glExp X t • p) = literalGLCoadjoint (glExp X t) (μ p) := by
  let F : ℝ → D := fun s => literalGLCoadjoint (glExp (-X) s) (μ (glExp X s • p))
  have hz (s : ℝ) : HasDerivAt F 0 s := actualInverseCoadjointOrbitDeriv_zero μ h₀ X p s
  have he : F t = F 0 := is_const_of_fderiv_eq_zero
    (fun s => (hz s).differentiableAt) (fun s => by
      rw [(hz s).hasFDerivAt.fderiv]
      ext x
      simp) t 0
  have hinit : F 0 = μ p := by
    change literalGLCoadjoint (glExp (-X) 0) (μ (glExp X 0 • p)) = μ p
    rw [glExp_zero, glExp_zero, one_smul, actualGLCoadjoint_one]
    rfl
  have ha := congrArg (fun ξ => literalGLCoadjoint (glExp X t) ξ) (he.trans hinit)
  change literalGLCoadjoint (glExp X t) (literalGLCoadjoint (glExp (-X) t)
      (μ (glExp X t • p))) = _ at ha
  rwa [actualGLCoadjoint_cancel_clock] at ha

#print axioms actualOrbitCoadjointDeriv_allTime
#print axioms actualInverseCoadjointOrbitDeriv_zero
#print axioms actualGL_exp_equivariance_of_infinitesimal

end CannasHarness.Chapter22ActualGLCoadjointExponentialEquivariance
