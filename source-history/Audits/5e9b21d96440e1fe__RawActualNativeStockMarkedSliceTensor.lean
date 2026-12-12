import CannasHarness.Chapter28ActualNativeStockMarkedSliceTensor

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open CannasHarness.Chapter28ActualUniformMarkedPeriodRotation
namespace RawActualNativeStockMarkedSliceTensor

abbrev K := Fin 2

def z : K→ℂ := fun i↦if i=0 then 1 else 2

theorem actual_both_period_weights_have_nonzero_signed_derivatives :
    let d : ℝ→L[ℝ](K→ℂ) := fderiv ℝ (actualUniformPeriodCurve z) 0
    d 1 0=actualMarkedPeriodLambda ∧ d 1 1=actualMarkedPeriodLambda*2 ∧ d 1 0≠0 := by
  let d : ℝ→L[ℝ](K→ℂ) := fderiv ℝ (actualUniformPeriodCurve z) 0
  have h : d=ContinuousLinearMap.toSpanSingleton ℝ (actualUniformPeriodRotation z) :=
    (actualUniformPeriodCurve_hasFDerivAt z).fderiv
  have h0 : d 1 0=actualMarkedPeriodLambda := by
    rw [h]
    change (((1:ℝ)•actualUniformPeriodRotation z) 0)=_
    rw [one_smul]
    change actualMarkedPeriodLambda*(if (0:K)=0 then 1 else 2)=_
    simp
  have h1 : d 1 1=actualMarkedPeriodLambda*2 := by
    rw [h]
    change (((1:ℝ)•actualUniformPeriodRotation z) 1)=_
    rw [one_smul]
    change actualMarkedPeriodLambda*(if (1:K)=0 then 1 else 2)=_
    simp
  exact ⟨h0,h1,(h0.symm ▸ actualMarkedPeriodLambda_ne_zero)⟩

theorem actual_half_unit_period_reverses_both_coordinates :
    actualUniformPeriodCurve z (1/2)= -z := by
  funext i
  change ((Circle.exp (2*Real.pi*(1/2)):ℂ)*z i)= -(z i)
  have h : 2*Real.pi*(1/2)=Real.pi := by ring
  rw [h,Circle.coe_exp,Complex.exp_pi_mul_I]
  simp

end RawActualNativeStockMarkedSliceTensor

#print axioms CannasHarness.Chapter28ActualUniformMarkedPeriodRotation.actualMarkedPeriodLambda_ne_zero
#print axioms CannasHarness.Chapter28ActualUniformMarkedPeriodRotation.actualUniformPeriodCurve_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualUniformMarkedPeriodRotation.actualFramePeriodCurve_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualNativeStockMarkedSliceTensor.actualNativeStockMarkedSliceGenerator
#print axioms CannasHarness.Chapter28ActualNativeStockMarkedSliceTensor.actualNativeStockMarkedCenterSliceTensor
#print axioms RawActualNativeStockMarkedSliceTensor.actual_both_period_weights_have_nonzero_signed_derivatives
#print axioms RawActualNativeStockMarkedSliceTensor.actual_half_unit_period_reverses_both_coordinates

