import CannasHarness.Chapter28ActualNativeStockHalfSkewCorrection

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section
open scoped Manifold ContDiff
open CannasHarness.Chapter28ActualNativeStockCenterGauge
open CannasHarness.Chapter28ActualStockPeriodActionJet
open CannasHarness.Chapter28ActualStockPeriodExponentialJet
open CannasHarness.Chapter29StandardCircleProductManifold
namespace RawActualNativeStockCenterGauge

abbrev K := Fin 1
abbrev T := K→Circle
abbrev D := CircleProductModel K
abbrev X := T×(Real × Complex)
abbrev V := D×(Real × Complex)
local notation "Iₓ" => 𝓘(ℝ,V)
local instance stockCharts : ChartedSpace D T := standardCircleProductChartedSpace K
local instance stockProductChart : ChartedSpace V X := prodChartedSpace D T (Real × Complex) (Real × Complex)
local notation "J" => actualStockPeriodExponentialJet (K:=K)

def unitVelocity : D := J (fun _=>1)
def realSlope : ℝ→L[ℝ]D := ContinuousLinearMap.toSpanSingleton ℝ unitVelocity

theorem unitVelocity_ne_zero : unitVelocity≠0 := by
  intro h
  have hz : J (1:K→ℝ)=J (0:K→ℝ) := h.trans (map_zero _).symm
  have h1 := congrArg (fun f : K→ℝ↦f 0) ((actualStockPeriodExponentialJet_bijective (K:=K)).1 hz)
  exact one_ne_zero h1

theorem actual_nonzero_compensating_native_jet :
    let C := actualNativeStockCenterGauge (S:=ℂ) realSlope
    (mfderiv Iₓ Iₓ (C:X→X) (1,0,0):V→L[ℝ]V) (0,1,0)=(unitVelocity,1,0) ∧
    (mfderiv Iₓ Iₓ (C:X→X) (1,0,0):V→L[ℝ]V) (0,1,0) ≠ (0,1,0) := by
  have he := actualNativeStockCenterGauge_derivative (S:=ℂ) realSlope ((0,1,0):V)
  have h :
      (mfderiv Iₓ Iₓ (actualNativeStockCenterGauge (S:=ℂ) realSlope:X→X) (1,0,0):V→L[ℝ]V) (0,1,0)
        =(unitVelocity,1,0) := he.trans (by
          apply Prod.ext
          · change 0+(1:ℝ)•unitVelocity=unitVelocity
            simp
          · rfl)
  refine ⟨h,?_⟩
  intro hz
  exact unitVelocity_ne_zero (congrArg Prod.fst (h.symm.trans hz))

theorem genuine_period_one_angular_motion :
    ((actualNativeStockCenterGauge (S:=ℂ) realSlope) (1,1/4,1)).1 0=Circle.exp (Real.pi/2) := by
  have hInv : actualStockCenterJetInverse (realSlope (1/4))=(fun _ : K↦(1/4:ℝ)) := by
    apply (actualStockPeriodExponentialJet_bijective (K:=K)).1
    rw [actualStockCenterJetInverse_cancel]
    change (1/4:ℝ) • J (fun _=>1)=J (fun _=>1/4)
    rw [←map_smul]
    congr 1
    funext i
    change (1/4:ℝ)*1=1/4
    simp
  change ((1:T)*actualStockCenterGaugeAngle realSlope (1/4)) 0=_
  rw [one_mul]
  unfold actualStockCenterGaugeAngle
  rw [hInv]
  change Circle.exp (2*Real.pi*(1/4))=Circle.exp (Real.pi/2)
  congr 1
  ring

end RawActualNativeStockCenterGauge

#print axioms CannasHarness.Chapter28ActualNativeStockCenterGauge.actualStockCenterGaugeAngle_hasMFDerivAt
#print axioms CannasHarness.Chapter28ActualNativeStockCenterGauge.actualNativeStockCenterGauge_center
#print axioms CannasHarness.Chapter28ActualNativeStockCenterGauge.actualNativeStockCenterGauge_commutes
#print axioms CannasHarness.Chapter28ActualNativeStockCenterGauge.actualNativeStockCenterGauge_base_map
#print axioms CannasHarness.Chapter28ActualNativeStockCenterGauge.actualNativeStockCenterGauge_mem_iff
#print axioms CannasHarness.Chapter28ActualNativeStockCenterGauge.actualNativeStockCenterGauge_derivative
#print axioms CannasHarness.Chapter28ActualNativeStockHalfSkewCorrection.actualNativeStockHalfSkew_corrects_identityTensor
#print axioms RawActualNativeStockCenterGauge.actual_nonzero_compensating_native_jet
#print axioms RawActualNativeStockCenterGauge.genuine_period_one_angular_motion

