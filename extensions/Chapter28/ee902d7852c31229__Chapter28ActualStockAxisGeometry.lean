import CannasHarness.Chapter28ActualAxisFactorInvariance
import Mathlib.Analysis.Complex.Circle

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4800000
noncomputable section
open Set Function Metric
open scoped ContDiff
namespace CannasHarness.Chapter28ActualStockAxisGeometry
open CannasHarness.Chapter28ActualAxisMomentFactor

variable {K Y:Type} [Fintype K] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
local notation "W" => (K→ℂ)
local notation "V" => Y×W

/-- Exact stock finite product rotation on the actual complex factors,
with the real free coordinate left untouched. -/
def actualStockComplexRotation (c:K→Circle) : W≃L[ℝ]W where
  toFun z i := (c i:ℂ)*z i
  invFun z i := (c i:ℂ)⁻¹*z i
  left_inv z := by funext i; simp only [←mul_assoc,inv_mul_cancel₀ (Circle.coe_ne_zero (c i)),one_mul]
  right_inv z := by funext i; simp only [←mul_assoc,mul_inv_cancel₀ (Circle.coe_ne_zero (c i)),one_mul]
  map_add' z w := by funext i; exact mul_add _ _ _
  map_smul' a z := by
    funext i
    change (c i:ℂ)*(a•z i)=a•((c i:ℂ)*z i)
    simp only [Complex.real_smul]
    ring
  continuous_toFun := continuous_pi (fun i↦continuous_const.mul (continuous_apply i))
  continuous_invFun := continuous_pi (fun i↦continuous_const.mul (continuous_apply i))

def actualStockTransverseRotation (Y:Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (c:K→Circle) : (Y×W)≃L[ℝ]Y×W :=
  (ContinuousLinearEquiv.refl ℝ Y).prodCongr (actualStockComplexRotation c)

omit [Fintype K] in
@[simp] theorem actualStockTransverseRotation_free (c:K→Circle) (x:V) :
    (actualStockTransverseRotation Y c x).1=x.1 := rfl

omit [Fintype K] in
@[simp] theorem actualStockTransverseRotation_axis (c:K→Circle) (x:V) (i:K) :
    (actualStockTransverseRotation Y c x).2 i=(c i:ℂ)*x.2 i := rfl

theorem actualStockTransverseRotation_norm (c:K→Circle) (x:V) :
    ‖actualStockTransverseRotation Y c x‖=‖x‖ := by
  rw [Prod.norm_def,Prod.norm_def,actualStockTransverseRotation_free]
  congr 1
  apply le_antisymm
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg x.2)).2
    intro i
    rw [actualStockTransverseRotation_axis,norm_mul,Circle.norm_coe,one_mul]
    exact norm_le_pi_norm x.2 i
  · apply (pi_norm_le_iff_of_nonneg (norm_nonneg (actualStockTransverseRotation Y c x).2)).2
    intro i
    have h := norm_le_pi_norm (actualStockTransverseRotation Y c x).2 i
    rwa [actualStockTransverseRotation_axis,norm_mul,Circle.norm_coe,one_mul] at h

variable [DecidableEq K]

def actualStockMomentAxisInclude (i:K) : ℂ→L[ℝ]V :=
  (ContinuousLinearMap.inr ℝ Y W).comp (ContinuousLinearMap.single (R:=ℝ) (φ:=fun _ : K↦ℂ) i)

def actualStockMomentAxisProject (i:K) : V→L[ℝ]ℂ :=
  (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : K↦ℂ) i).comp (ContinuousLinearMap.snd ℝ Y W)

omit [Fintype K] [DecidableEq K] in
@[simp] theorem actualStockMomentAxisProject_apply (i:K) (x:V) :
    actualStockMomentAxisProject i x=x.2 i := rfl

omit [Fintype K] in
@[simp] theorem actualStockMomentAxisInclude_pair (i:K) (z:ℂ) :
    actualStockMomentAxisInclude (Y:=Y) i z=(0,Pi.single i z) := rfl

omit [Fintype K] in
@[simp] theorem actualStockMomentAxisProject_include (i:K) (z:ℂ) :
    actualStockMomentAxisProject i (actualStockMomentAxisInclude (Y:=Y) i z)=z := by simp

omit [Fintype K] in
theorem actualStockMomentAxisInclude_rotates (c:K→Circle) (i:K) (z:ℂ) :
    actualStockTransverseRotation Y c (actualStockMomentAxisInclude i z)=
      actualStockMomentAxisInclude i ((c i:ℂ)*z) := by
  apply Prod.ext
  · rfl
  · funext j
    rw [actualStockTransverseRotation_axis,actualStockMomentAxisInclude_pair,actualStockMomentAxisInclude_pair]
    by_cases h : j=i
    · subst j; simp
    · simp [Pi.single_eq_of_ne h]

/-- The actual one-axis contraction is a self-map on every stock
closed spatial ball; this is verified coordinatewise, even if the
chosen active set is empty. -/
theorem actualStockMomentAxisLine_mem_closedBall (i:K) (r:ℝ) (hr:0≤r)
    (x:V) (hx:x∈closedBall 0 r) (t:ℝ) (ht:t∈Icc (0:ℝ) 1) :
    actualMomentAxisLine (actualStockMomentAxisInclude i) (actualStockMomentAxisProject i) (x,t)∈closedBall 0 r := by
  rw [mem_closedBall,dist_zero_right,Prod.norm_def,max_le_iff] at hx ⊢
  have hR := (pi_norm_le_iff_of_nonneg hr).1 hx.2
  refine ⟨?_,(pi_norm_le_iff_of_nonneg hr).2 ?_⟩
  · simpa [actualMomentAxisLine] using hx.1
  · intro j
    by_cases h : j=i
    · subst j
      have e₂ : (actualMomentAxisLine (actualStockMomentAxisInclude i)
          (actualStockMomentAxisProject i) (x,t)).2 i=t•x.2 i :=
        actualMomentAxisLine_project _ _ (actualStockMomentAxisProject_include (Y:=Y) i) x t
      rw [e₂,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht.1]
      exact (mul_le_mul_of_nonneg_right ht.2 (norm_nonneg _)).trans (by simpa using hR i)
    · have e₂ : (actualMomentAxisLine (actualStockMomentAxisInclude i)
          (actualStockMomentAxisProject i) (x,t)).2 j=x.2 j := by
        simp [actualMomentAxisLine,Pi.single_eq_of_ne h]
      rw [e₂]
      exact hR j

#print axioms actualStockTransverseRotation_norm
#print axioms actualStockMomentAxisInclude_rotates
#print axioms actualStockMomentAxisLine_mem_closedBall
end CannasHarness.Chapter28ActualStockAxisGeometry
