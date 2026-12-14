import CannasHarness.Chapter21ActualRealOperatorGLAdjoint
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
Cannas §21.5 PDF p139 b002 (printed p131): operator commutator for
the actual finite-dimensional real GL(V). The clock is the literal
operator-norm exponential as a unit in the verified native atlas,
not a matrix clock or an assigned tangent. The derivative of Ad along
it is computed in operator norm before it is evaluated on Y.
-/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option warningAsError true
noncomputable section

open Function Module NormedSpace Topology
open scoped Manifold ContDiff

namespace CannasHarness.Chapter21ActualRealOperatorGLExpAdjoint

open Chapter21ActualRealOperatorGL Chapter21ActualRealOperatorGLLieGroup
  Chapter21ActualRealOperatorGLAdjoint

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "A" => V →L[ℝ] V
local notation "U" => (V →L[ℝ] V)ˣ
local notation "IA" => 𝓘(ℝ,A)
local notation "IR" => 𝓘(ℝ,ℝ)

/-- The actual operator commutator, continuously linear in the second
argument for the original operator norm. -/
def actualOperatorBracket (X : A) : A →L[ℝ] A :=
  ContinuousLinearMap.mul ℝ A X - (ContinuousLinearMap.mul ℝ A).flip X

theorem actualOperatorBracket_apply (X Y : A) :
    actualOperatorBracket X Y = X*Y-Y*X := rfl

variable [FiniteDimensional ℝ V]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private local instance operatorEndComplete : CompleteSpace A :=
  FiniteDimensional.complete ℝ A

private theorem operator_exp_add_of_commute {X Y : A} (h : Commute X Y) :
    exp (X+Y) = exp X * exp Y :=
  exp_add_of_commute_of_mem_ball (𝕂 := ℝ) h
    ((expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)
    ((expSeries_radius_eq_top ℝ A).symm ▸ edist_lt_top _ _)

/-- The actual exponential in the real continuous endomorphism ring,
with explicit actual inverse. -/
def nativeOperatorExp (X : A) (t : ℝ) : U where
  val := exp (t • X)
  inv := exp (t • (-X))
  val_inv := by
    rw [smul_neg,← operator_exp_add_of_commute ((Commute.refl (t • X)).neg_right),add_neg_cancel,exp_zero]
  inv_val := by
    rw [smul_neg,← operator_exp_add_of_commute ((Commute.refl (t • X)).neg_left),neg_add_cancel,exp_zero]

theorem nativeOperatorExp_zero (X : A) : nativeOperatorExp X 0 = 1 := by
  apply Units.ext
  change exp ((0 : ℝ) • X) = 1
  rw [zero_smul,exp_zero]

theorem nativeOperatorExp_add (X : A) (s t : ℝ) :
    nativeOperatorExp X (s+t) = nativeOperatorExp X s * nativeOperatorExp X t := by
  apply Units.ext
  change exp ((s+t) • X) = exp (s • X) * exp (t • X)
  rw [add_smul,operator_exp_add_of_commute (((Commute.refl X).smul_right t).smul_left s)]

theorem nativeOperatorExp_smooth (b : Basis ι ℝ V) (X : A) :
    letI := operatorGLChartedSpace b
    ContMDiff IR IA ∞ (nativeOperatorExp X) := by
  letI := operatorGLChartedSpace b
  apply ContMDiff.of_comp_isOpenEmbedding (operatorUnits_val_open b)
  change ContMDiff IR IA ∞ (fun t : ℝ => exp (t • X))
  have he : ContDiff ℝ ∞ (exp : A → A) :=
    contDiff_iff_contDiffAt.mpr fun Y => (exp_analytic (𝕂 := ℝ) Y).contDiffAt
  exact (he.comp (contDiff_id.smul contDiff_const)).contMDiff

theorem nativeOperatorExp_mfderiv (b : Basis ι ℝ V) (X : A) (t : ℝ) :
    letI := operatorGLChartedSpace b
    (mfderiv IR IA (nativeOperatorExp X) t (1 : ℝ) : A) = (nativeOperatorExp X t).val * X := by
  letI := operatorGLChartedSpace b
  letI : IsManifold IA ∞ U := operatorGL_isManifold b
  let j : U → A := fun g => g.val
  have hj : MDifferentiableAt IA IA j (nativeOperatorExp X t) :=
    (nativeOperatorGL_smooth_val b).contMDiffAt.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt IR IA (nativeOperatorExp X) t :=
    (nativeOperatorExp_smooth b X).contMDiffAt.mdifferentiableAt (by simp)
  have hc := mfderiv_comp_apply (f := nativeOperatorExp X) (g := j) t hj hf (1 : ℝ)
  have hd : HasDerivAt (fun s : ℝ => (nativeOperatorExp X s).val)
      ((nativeOperatorExp X t).val * X) t :=
    hasDerivAt_exp_smul_const X t
  change mfderiv IR IA (fun s : ℝ => (nativeOperatorExp X s).val) t (1 : ℝ) =
    mfderiv IA IA ((↑) : U → A) (nativeOperatorExp X t)
      (mfderiv IR IA (nativeOperatorExp X) t (1 : ℝ)) at hc
  rw [mfderiv_eq_fderiv,hd.hasFDerivAt.fderiv,actualOperatorGL_val_mfderiv b] at hc
  change (1 : ℝ) • ((nativeOperatorExp X t).val * X) =
    (mfderiv IR IA (nativeOperatorExp X) t (1 : ℝ) : A) at hc
  simpa only [one_smul] using hc.symm

theorem nativeOperatorExp_at_unit_velocity (b : Basis ι ℝ V) (X : A) :
    letI := operatorGLChartedSpace b
    (mfderiv IR IA (nativeOperatorExp X) 0 (1 : ℝ) : A) = X := by
  letI := operatorGLChartedSpace b
  rw [nativeOperatorExp_mfderiv b X 0,nativeOperatorExp_zero,Units.val_one,one_mul]

private theorem operatorExp_curve_zero_derivative (X : A) :
    HasDerivAt (fun t : ℝ => exp (t • X)) X 0 := by
  simpa only [zero_smul,exp_zero,one_mul] using hasDerivAt_exp_smul_const (𝕂 := ℝ) X 0

private theorem operatorExp_postcompose_zero (L : A →L[ℝ] (A →L[ℝ] A)) (X : A) :
    HasDerivAt (fun t : ℝ => L (exp (t • X))) (L X) 0 := by
  have hL : HasFDerivAt (L : A → (A →L[ℝ] A)) L (exp ((0 : ℝ) • X)) :=
    L.hasFDerivAt
  exact HasFDerivAt.comp_hasDerivAt (f := fun t : ℝ => exp (t • X)) (f' := X)
    (l := (L : A → (A →L[ℝ] A))) (l' := L) (0 : ℝ) hL (operatorExp_curve_zero_derivative X)

set_option maxHeartbeats 1000000 in
/-- Direct operator-norm product rule for the actual native Ad after
the actual operator exponential. No matrix comparison or pointwise
weak derivative is used to prove the derivative. -/
theorem nativeOperatorAdjoint_exp_hasDerivAt (b : Basis ι ℝ V) (X : A) :
    HasDerivAt (fun t : ℝ => actualNativeOperatorAdjoint b (nativeOperatorExp X t))
      (actualOperatorBracket X) 0 := by
  let B : A →L[ℝ] (A →L[ℝ] A) := ContinuousLinearMap.mul ℝ A
  have hl := operatorExp_postcompose_zero B X
  have hr := operatorExp_postcompose_zero B.flip (-X)
  have h := hr.clm_comp hl
  have he : (fun t : ℝ => (B.flip (exp (t • (-X)))).comp (B (exp (t • X)))) =
      fun t : ℝ => actualNativeOperatorAdjoint b (nativeOperatorExp X t) := by
    funext t
    ext Y : 1
    exact (actualNativeOperatorAdjoint_apply b (nativeOperatorExp X t) Y).symm
  have hd : (B.flip (-X)).comp (B (exp ((0 : ℝ) • X))) +
      (B.flip (exp ((0 : ℝ) • (-X)))).comp (B X) = actualOperatorBracket X := by
    ext Y : 1
    change (exp ((0 : ℝ) • X)*Y)*(-X) + (X*Y)*exp ((0 : ℝ) • (-X)) = X*Y-Y*X
    simp only [zero_smul,exp_zero,one_mul,mul_one,mul_neg,sub_eq_add_neg,add_comm]
  rw [he,hd] at h
  exact h

theorem nativeOperatorAdjoint_exp_printed_commutator (b : Basis ι ℝ V) (X Y : A) :
    HasDerivAt (fun t : ℝ => actualNativeOperatorAdjoint b (nativeOperatorExp X t) Y)
      (X*Y-Y*X) 0 := by
  simpa [actualOperatorBracket_apply] using
    (nativeOperatorAdjoint_exp_hasDerivAt b X).clm_apply (hasDerivAt_const 0 Y)

#print axioms nativeOperatorExp_zero
#print axioms nativeOperatorExp_add
#print axioms nativeOperatorExp_smooth
#print axioms nativeOperatorExp_mfderiv
#print axioms nativeOperatorExp_at_unit_velocity
#print axioms nativeOperatorAdjoint_exp_hasDerivAt
#print axioms nativeOperatorAdjoint_exp_printed_commutator
end CannasHarness.Chapter21ActualRealOperatorGLExpAdjoint
