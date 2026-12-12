import CannasHarness.Chapter28CalibratedExponential
import CannasHarness.Chapter29IntervalResidualFullMomentMap

/-! Actual Mathlib Circle, its unchanged standard analytic sphere atlas,
and exp(2*pi*i*t), calibrated by the previously checked native generator.
No AddCircle quotient or missing historical atlas is substituted. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28CircleCalibratedExponential
open CannasHarness.Chapter28CalibratedExponential
open CannasHarness.Chapter29IntervalResidualAction
open CannasHarness.Chapter29IntervalResidualSmooth
open CannasHarness.Chapter29IntervalResidualHamiltonian
open CannasHarness.Chapter29IntervalResidualFullMomentMap
local instance : Fact (Module.finrank ℝ ℂ = 1+1) := Complex.finrank_real_complex_fact

/-- Original native identity tangent coordinates, not a re-atlas. -/
def circleExpNative (X : CircleModel) : Circle := unitPeriodCircle (unitLieCoordinate X)

theorem circleExpNative_smooth :
    ContMDiff 𝓘(ℝ,CircleModel) 𝓘(ℝ,CircleModel) ∞ circleExpNative :=
  unitPeriodCircle_contMDiff.comp unitLieCoordinate.contDiff.contMDiff

theorem circleExpNative_zero : circleExpNative 0 = 1 := by
  simp [circleExpNative]

theorem circleExpNative_add (X Y : CircleModel) : circleExpNative (X+Y) = circleExpNative X * circleExpNative Y := by
  simp only [circleExpNative,unitPeriodCircle,map_add,mul_add,Circle.exp_add]

/-- Its ORIGINAL native derivative at zero is identity, from the exact
actual generator of t -> exp(2*pi*i*t), not a supplied calibration. -/
theorem circleExpNative_derivative_zero :
    (show CircleModel →L[ℝ] CircleModel from
      mfderiv 𝓘(ℝ,CircleModel) 𝓘(ℝ,CircleModel) circleExpNative 0) =
        ContinuousLinearMap.id ℝ CircleModel := by
  have hc := mfderiv_comp (f := unitLieCoordinate) (g := unitPeriodCircle) (0 : CircleModel)
    (unitPeriodCircle_contMDiff.mdifferentiableAt (by simp)) unitLieCoordinate.differentiableAt.mdifferentiableAt
  rw [mfderiv_eq_fderiv,unitLieCoordinate.fderiv] at hc
  apply ContinuousLinearMap.ext
  intro X
  have H := congrArg (fun A : CircleModel →L[ℝ] CircleModel ↦ A X) hc
  have hzero : unitLieCoordinate (0 : CircleModel) = 0 := map_zero _
  let P : ℝ →L[ℝ] CircleModel := mfderiv 𝓘(ℝ,ℝ) 𝓘(ℝ,CircleModel) unitPeriodCircle 0
  have hp (t : ℝ) : P t = t • generatorModel := by
    change P t = t • P 1
    conv_lhs => rw [show t = t • (1 : ℝ) by simp]
    exact P.map_smul t 1
  change (show CircleModel →L[ℝ] CircleModel from
    mfderiv 𝓘(ℝ,CircleModel) 𝓘(ℝ,CircleModel) circleExpNative 0) X = X
  have HE : (show CircleModel →L[ℝ] CircleModel from
      mfderiv 𝓘(ℝ,CircleModel) 𝓘(ℝ,CircleModel) circleExpNative 0) X = P (unitLieCoordinate X) := by
    convert! H using 1
    rw [hzero]
    rfl
  exact HE.trans ((hp _).trans (unitLieCoordinate_smul_generator X))

/-- Concrete actual exponential on the original Mathlib Circle. -/
def circleCalibratedExponential : CalibratedExponential CircleModel Circle where
  exp := circleExpNative
  zero := circleExpNative_zero
  add := circleExpNative_add
  smooth := circleExpNative_smooth
  derivative_zero := circleExpNative_derivative_zero

/-- The period normalization remains literally one, in native generator units. -/
theorem circleExpNative_period_one (X : CircleModel) :
    circleExpNative (X+generatorModel) = circleExpNative X := by
  rw [circleExpNative_add]
  have hg : circleExpNative generatorModel = 1 := by
    simp only [circleExpNative,unitLieCoordinate_generator]
    simpa only [zero_add] using (unitPeriodCircle_periodic 0).trans unitPeriodCircle_zero
  rw [hg,mul_one]

end CannasHarness.Chapter28CircleCalibratedExponential
