import CannasHarness.Chapter21ActualRealGLRepresentations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
Cannas da Silva §21.5 p139 (printed p131) b002 and b004.
The old matrix calculation tests a single Y. Here the derivative
is in operator norm on the actual native GL(n) and its continuous dual,
with the fixed inverse convention, and the trace model compares the
two distinct signs. No separate tangent Lie group is substituted.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Set Function NormedSpace
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff

namespace CannasHarness.Chapter21ActualRealGLInfinitesimal
open CannasHarness.Chapter21ActualRealMatrixAdjoint
open CannasHarness.Chapter21ActualRealGLLieGroup
open CannasHarness.Chapter21ActualRealGLCoadjointTrace
open CannasHarness.Chapter21ActualRealGLRepresentations

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ
local notation "G" => GL ι ℝ
local notation "D" => M →L[ℝ] ℝ
local notation "IM" => 𝓘(ℝ,M)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IA" => 𝓘(ℝ,M →L[ℝ] M)
local notation "IC" => 𝓘(ℝ,D →L[ℝ] D)
attribute [local instance] nativeGLChartedSpace nativeGL_isManifold

theorem nativeGLExp_smooth (X : M) : ContMDiff IR IM ∞ (glExp X) := by
  apply ContMDiff.of_comp_isOpenEmbedding (gl_matrix_open_embedding (ι := ι))
  change ContMDiff IR IM ∞ (fun t : ℝ => exp (t • X))
  have he : ContDiff ℝ ∞ (exp : M → M) :=
    contDiff_iff_contDiffAt.mpr fun A => (exp_analytic (𝕂 := ℝ) A).contDiffAt
  exact (he.comp (contDiff_id.smul contDiff_const)).contMDiff

/-- Unlike a left-trivialized tangent, the actual GL open chart uses
the ambient velocity exp(tX) X at each time. -/
theorem nativeGLExp_mfderiv (X : M) (t : ℝ) :
    mfderiv IR IM (glExp X) t (1 : ℝ) = (glExp X t).val * X := by
  let j : G → M := fun g => g.val
  have hj := literalGLInclusion_hasMFDerivAt (glExp X t)
  have hf : MDifferentiableAt IR IM (glExp X) t :=
    (nativeGLExp_smooth X).contMDiffAt.mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply (f := glExp X) (g := j) t
    hj.mdifferentiableAt hf (1 : ℝ)
  have hE : HasDerivAt (fun s : ℝ => (glExp X s).val) ((glExp X t).val * X) t :=
    hasDerivAt_exp_smul_const X t
  change mfderiv IR IM (fun s : ℝ => (glExp X s).val) t (1 : ℝ) =
    mfderiv IM IM j (glExp X t) (mfderiv IR IM (glExp X) t (1 : ℝ)) at hc
  rw [mfderiv_eq_fderiv,hE.hasFDerivAt.fderiv,hj.mfderiv] at hc
  change (1 : ℝ) • ((glExp X t).val * X) = mfderiv IR IM (glExp X) t (1 : ℝ) at hc
  simpa only [one_smul] using hc.symm

private theorem glExp_inverse_neg (X : M) (t : ℝ) : (glExp X t)⁻¹ = glExp (-X) t := by
  apply Units.ext
  rfl

def nativeGLAdGenerator (X : M) : M →L[ℝ] M :=
  ContinuousLinearMap.mul ℝ M X - (ContinuousLinearMap.mul ℝ M).flip X

theorem nativeGLAdGenerator_eval (X Y : M) : nativeGLAdGenerator X Y = X*Y-Y*X := rfl

def nativeGLCoAdGenerator (X : M) : D →L[ℝ] D :=
  -(ContinuousLinearMap.compL ℝ M M ℝ).flip (nativeGLAdGenerator X)

theorem nativeGLCoAdGenerator_eval (X : M) (ξ : D) (Y : M) :
    nativeGLCoAdGenerator X ξ Y = -ξ (X*Y-Y*X) := rfl

private theorem nativeGLAdjoint_exp_point (X Y : M) (t : ℝ) :
    HasDerivAt (fun s : ℝ => literalGLAdjoint (glExp X s) Y)
      (nativeGLAdGenerator X (literalGLAdjoint (glExp X t) Y)) t := by
  have he (s : ℝ) : literalGLAdjoint (glExp X s) Y = glAdjointLinear (glExp X s) Y :=
    literalGLAdjoint_eq_matrix _ _
  simpa only [he,nativeGLAdGenerator_eval] using glExp_actual_adjoint_hasDerivAt X Y t

/-- The derivative holds in the operator norm, not only after fixing a Y. -/
theorem nativeGLAdjoint_exp_hasDerivAt (X : M) (t : ℝ) :
    HasDerivAt (fun s : ℝ => literalGLAdjoint (glExp X s))
      ((nativeGLAdGenerator X).comp (literalGLAdjoint (glExp X t))) t := by
  let f : ℝ → (M →L[ℝ] M) := fun s => literalGLAdjoint (glExp X s)
  have hh : ContMDiff IR IA ∞ f :=
    (actualGLAdjoint_operator_smooth (ι := ι)).comp (nativeGLExp_smooth X)
  have h : HasDerivAt f (deriv f t) t :=
    (hh.contDiff.differentiable (by simp) t).hasDerivAt
  have he : deriv f t = (nativeGLAdGenerator X).comp (literalGLAdjoint (glExp X t)) := by
    ext Y : 1
    have hY : HasDerivAt (fun s : ℝ => f s Y) ((deriv f t) Y) t := by
      simpa using h.clm_apply (hasDerivAt_const t Y)
    exact hY.deriv.symm.trans (nativeGLAdjoint_exp_point X Y t).deriv
  simpa only [he] using h

private theorem nativeGLCoadjoint_exp_point (X : M) (ξ : D) (Y : M) (t : ℝ) :
    HasDerivAt (fun s : ℝ => literalGLCoadjoint (glExp X s) ξ Y)
      (literalGLCoadjoint (glExp X t) (nativeGLCoAdGenerator X ξ) Y) t := by
  have hg (s : ℝ) :
      literalGLCoadjoint (glExp X s) ξ Y = ξ (literalGLAdjoint (glExp (-X) s) Y) := by
    change ξ (literalGLAdjoint (glExp X s)⁻¹ Y) = _
    rw [glExp_inverse_neg]
  simp only [hg]
  have ha := (hasDerivAt_const t ξ).clm_apply (nativeGLAdjoint_exp_point (-X) Y t)
  have he :
      ξ (nativeGLAdGenerator (-X) (literalGLAdjoint (glExp (-X) t) Y)) =
        nativeGLCoAdGenerator X ξ (literalGLAdjoint (glExp (-X) t) Y) := by
    rw [nativeGLAdGenerator_eval,nativeGLCoAdGenerator_eval,neg_mul,mul_neg,
      neg_sub_neg,← map_neg,neg_sub]
  have hf : ∀ Z : D, literalGLCoadjoint (glExp X t) Z Y =
      Z (literalGLAdjoint (glExp (-X) t) Y) := by
    intro Z
    change Z (literalGLAdjoint (glExp X t)⁻¹ Y) = _
    rw [glExp_inverse_neg]
  rw [hf]
  simpa [he] using ha

/-- The inverse-dual infinitesimal action, in the true dual operator norm. -/
theorem nativeGLCoadjoint_exp_hasDerivAt (X : M) (t : ℝ) :
    HasDerivAt (fun s : ℝ => literalGLCoadjoint (glExp X s))
      ((literalGLCoadjoint (glExp X t)).comp (nativeGLCoAdGenerator X)) t := by
  let f : ℝ → (D →L[ℝ] D) := fun s => literalGLCoadjoint (glExp X s)
  have hh : ContMDiff IR IC ∞ f :=
    (actualGLCoadjoint_operator_smooth (ι := ι)).comp (nativeGLExp_smooth X)
  have h : HasDerivAt f (deriv f t) t :=
    (hh.contDiff.differentiable (by simp) t).hasDerivAt
  have he : deriv f t = (literalGLCoadjoint (glExp X t)).comp (nativeGLCoAdGenerator X) := by
    ext ξ Y
    have hξ : HasDerivAt (fun s : ℝ => f s ξ) ((deriv f t) ξ) t := by
      simpa using h.clm_apply (hasDerivAt_const t ξ)
    have hY : HasDerivAt (fun s : ℝ => f s ξ Y) ((deriv f t) ξ Y) t := by
      simpa using hξ.clm_apply (hasDerivAt_const t Y)
    exact hY.deriv.symm.trans (nativeGLCoadjoint_exp_point X ξ Y t).deriv
  simpa only [he] using h

private theorem nativeGLExp_zero_mfderiv (X : M) :
    mfderiv IR IM (glExp X) 0 (1 : ℝ) = X := by
  rw [nativeGLExp_mfderiv,glExp_zero,Units.val_one,one_mul]

theorem nativeGLAdjoint_mfderiv_identity (X : M) :
    mfderiv IM IA (literalGLAdjoint (ι := ι)) (1 : G) X = nativeGLAdGenerator X := by
  let f := literalGLAdjoint (ι := ι)
  have hf : MDifferentiableAt IM IA f (glExp X 0) :=
    (actualGLAdjoint_operator_smooth (ι := ι)).contMDiffAt.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt IR IM (glExp X) 0 :=
    (nativeGLExp_smooth X).contMDiffAt.mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply (f := glExp X) (g := f) 0 hf hg (1 : ℝ)
  change mfderiv IR IA (fun t : ℝ => literalGLAdjoint (glExp X t)) 0 (1 : ℝ) =
    mfderiv IM IA f (glExp X 0) (mfderiv IR IM (glExp X) 0 (1 : ℝ)) at hc
  rw [mfderiv_eq_fderiv,(nativeGLAdjoint_exp_hasDerivAt X 0).hasFDerivAt.fderiv,
    nativeGLExp_zero_mfderiv,glExp_zero,actualGLAdjoint_one] at hc
  change (1 : ℝ) • ((nativeGLAdGenerator X).comp (ContinuousLinearMap.id ℝ M)) = _ at hc
  simpa only [one_smul,ContinuousLinearMap.comp_id] using hc.symm

theorem nativeGLCoadjoint_mfderiv_identity (X : M) :
    mfderiv IM IC (literalGLCoadjoint (ι := ι)) (1 : G) X = nativeGLCoAdGenerator X := by
  let f := literalGLCoadjoint (ι := ι)
  have hf : MDifferentiableAt IM IC f (glExp X 0) :=
    (actualGLCoadjoint_operator_smooth (ι := ι)).contMDiffAt.mdifferentiableAt (by simp)
  have hg : MDifferentiableAt IR IM (glExp X) 0 :=
    (nativeGLExp_smooth X).contMDiffAt.mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply (f := glExp X) (g := f) 0 hf hg (1 : ℝ)
  change mfderiv IR IC (fun t : ℝ => literalGLCoadjoint (glExp X t)) 0 (1 : ℝ) =
    mfderiv IM IC f (glExp X 0) (mfderiv IR IM (glExp X) 0 (1 : ℝ)) at hc
  rw [mfderiv_eq_fderiv,(nativeGLCoadjoint_exp_hasDerivAt X 0).hasFDerivAt.fderiv,
    nativeGLExp_zero_mfderiv,glExp_zero,actualGLCoadjoint_one] at hc
  change (1 : ℝ) • ((ContinuousLinearMap.id ℝ D).comp (nativeGLCoAdGenerator X)) = _ at hc
  simpa only [one_smul,ContinuousLinearMap.id_comp] using hc.symm

/-- The negative precomposition converts to the positive commutator
under the already accepted, explicit full trace isomorphism. -/
theorem nativeGLCoadjoint_trace_generator (X A : M) :
    nativeGLCoAdGenerator X (actualGLTraceDual A) = actualGLTraceDual (X*A-A*X) := by
  ext Y
  rw [nativeGLCoAdGenerator_eval,actualGLTraceDual_apply,actualGLTraceDual_apply]
  rw [mul_sub, sub_mul, Matrix.trace_sub, Matrix.trace_sub, neg_sub]
  have hcyc : Matrix.trace (A * (Y * X)) = Matrix.trace ((X*A)*Y) := by
    calc
      Matrix.trace (A * (Y * X)) = Matrix.trace ((A*Y)*X) := by rw [Matrix.mul_assoc]
      _ = Matrix.trace (X*(A*Y)) := Matrix.trace_mul_comm _ _
      _ = Matrix.trace ((X*A)*Y) := by rw [Matrix.mul_assoc]
  rw [hcyc,Matrix.mul_assoc A X Y]

#print axioms nativeGLExp_smooth
#print axioms nativeGLExp_mfderiv
#print axioms nativeGLAdGenerator_eval
#print axioms nativeGLCoAdGenerator_eval
#print axioms nativeGLAdjoint_exp_hasDerivAt
#print axioms nativeGLCoadjoint_exp_hasDerivAt
#print axioms nativeGLAdjoint_mfderiv_identity
#print axioms nativeGLCoadjoint_mfderiv_identity
#print axioms nativeGLCoadjoint_trace_generator
end CannasHarness.Chapter21ActualRealGLInfinitesimal
