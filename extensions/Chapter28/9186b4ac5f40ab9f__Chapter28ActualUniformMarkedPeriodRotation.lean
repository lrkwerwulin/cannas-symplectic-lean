import CannasHarness.Chapter28ActualBookPolarDerivative

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Function
open scoped ContDiff
namespace CannasHarness.Chapter28ActualUniformMarkedPeriodRotation
open CannasHarness.Chapter28ActualBookPolarDerivative

/-- The actual signed unit-period complex Lie velocity. -/
def actualMarkedPeriodLambda : ℂ := (((2:ℝ)*Real.pi:ℝ):ℂ)*Complex.I

theorem actualMarkedPeriodLambda_ne_zero : actualMarkedPeriodLambda≠0 := by
  unfold actualMarkedPeriodLambda
  exact mul_ne_zero (by exact_mod_cast (mul_ne_zero (by norm_num : (2:ℝ)≠0) Real.pi_ne_zero)) Complex.I_ne_zero

/-- Multiplication by the literal 2πi, and its true smooth inverse
on the real model of the complex weight space. -/
def actualScalarPeriodRotation : ℂ≃L[ℝ]ℂ where
  toLinearEquiv :=
    { toFun := fun z↦actualMarkedPeriodLambda*z
      invFun := fun z↦actualMarkedPeriodLambda⁻¹*z
      left_inv := fun z↦inv_mul_cancel_left₀ actualMarkedPeriodLambda_ne_zero z
      right_inv := fun z↦mul_inv_cancel_left₀ actualMarkedPeriodLambda_ne_zero z
      map_add' := fun a b↦mul_add _ _ _
      map_smul' := by intro r z; simp [Complex.real_smul,mul_left_comm] }
  continuous_toFun := continuous_const.mul continuous_id
  continuous_invFun := continuous_const.mul continuous_id

variable {K S : Type} [Fintype K] [NormedAddCommGroup S] [NormedSpace ℝ S]

def actualUniformPeriodRotation : (K→ℂ)≃L[ℝ](K→ℂ) :=
  ContinuousLinearEquiv.piCongrRight (fun _ : K↦actualScalarPeriodRotation)

def actualUniformPeriodCurve (z:K→ℂ) (t:ℝ) (k:K) : ℂ :=
  bookPolarAngularFactor t*z k

theorem actualBookPolarAngularFactor_zero : bookPolarAngularFactor 0=1 := by
  simp [bookPolarAngularFactor]

omit [Fintype K] in
theorem actualUniformPeriodCurve_zero (z:K→ℂ) : actualUniformPeriodCurve z 0=z := by
  funext k
  simp [actualUniformPeriodCurve,actualBookPolarAngularFactor_zero]

omit [Fintype K] in
/-- The actual simultaneous phase path has its exact 2πi first
jet, computed natively as a real differentiable path. -/
theorem actualUniformPeriodCurve_hasFDerivAt (z:K→ℂ) :
    HasFDerivAt (actualUniformPeriodCurve z)
      (ContinuousLinearMap.toSpanSingleton ℝ (actualUniformPeriodRotation z)) 0 := by
  apply hasFDerivAt_pi'.mpr
  intro i
  have hD := (bookPolarAngularFactor_hasDerivAt 0).mul_const (z i)
  rw [actualBookPolarAngularFactor_zero,mul_one] at hD
  have h : HasFDerivAt (fun t:ℝ↦actualUniformPeriodCurve z t i)
      (ContinuousLinearMap.toSpanSingleton ℝ (actualMarkedPeriodLambda*z i)) 0 :=
    hD.hasFDerivAt
  apply h.congr_fderiv
  apply ContinuousLinearMap.ext
  intro t
  rfl

def actualFramePeriodRotation (Ψ : S≃L[ℝ](K→ℂ)) : S≃L[ℝ]S :=
  Ψ.trans ((actualUniformPeriodRotation (K:=K)).trans Ψ.symm)

def actualFramePeriodCurve (Ψ:S≃L[ℝ](K→ℂ)) (w:S) (t:ℝ) : S :=
  Ψ.symm (actualUniformPeriodCurve (Ψ w) t)

omit [Fintype K] in
theorem actualFramePeriodCurve_zero (Ψ:S≃L[ℝ](K→ℂ)) (w:S) :
    actualFramePeriodCurve Ψ w 0=w := by
  unfold actualFramePeriodCurve
  rw [actualUniformPeriodCurve_zero,Ψ.symm_apply_apply]

/-- Transport the genuine stock unit-period derivative through the
actual real-linear complex-slice frame, without identifying a stock
period with a raw radian coordinate. -/
theorem actualFramePeriodCurve_hasFDerivAt (Ψ:S≃L[ℝ](K→ℂ)) (w:S) :
    HasFDerivAt (actualFramePeriodCurve Ψ w)
      (ContinuousLinearMap.toSpanSingleton ℝ (actualFramePeriodRotation Ψ w)) 0 := by
  let U := actualUniformPeriodRotation (K:=K)
  have h := Ψ.symm.toContinuousLinearMap.hasFDerivAt.comp (0:ℝ)
    (actualUniformPeriodCurve_hasFDerivAt (Ψ w))
  have hEq : Ψ.symm.toContinuousLinearMap.comp (ContinuousLinearMap.toSpanSingleton ℝ (U (Ψ w)))=
      ContinuousLinearMap.toSpanSingleton ℝ (actualFramePeriodRotation Ψ w) := by
    apply ContinuousLinearMap.ext
    intro r
    change Ψ.symm (r•U (Ψ w))=r•Ψ.symm (U (Ψ w))
    exact map_smul Ψ.symm r _
  exact h.congr_fderiv hEq

end CannasHarness.Chapter28ActualUniformMarkedPeriodRotation

