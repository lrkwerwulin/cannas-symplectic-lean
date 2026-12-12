import CannasHarness.Chapter24ActualHW18VaryingMomentumEnergy
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Time quadrature for the original angle on any open real interval.
The integration never divides by the height velocity, so the formula
is valid at actual height turning points as well. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Interval
open Set MeasureTheory
namespace CannasHarness.Smooth.Ch24HW18

def sphericalPendulumAngularQuadrature (j : ℝ) (z : ℝ → AxialHeightDomain) (t₀ t : ℝ) : ℝ :=
  ∫ s in t₀..t, sphericalAngularSpeed j (z s).val

@[simp] theorem sphericalPendulumAngularQuadrature_at_start (j : ℝ)
    (z : ℝ → AxialHeightDomain) (t₀ : ℝ) :
    sphericalPendulumAngularQuadrature j z t₀ t₀ = 0 :=
  intervalIntegral.integral_same

theorem sphericalAngularSpeed_continuousOn (j : ℝ) (z : ℝ → AxialHeightDomain)
    {U : Set ℝ} (hZ : ContinuousOn z U) :
    ContinuousOn (fun t => sphericalAngularSpeed j (z t).val) U := by
  have h := continuous_subtype_val.comp_continuousOn hZ
  have hd : ContinuousOn (fun s => 1-(z s).val^2) U := continuousOn_const.sub (h.pow 2)
  exact (continuousOn_const : ContinuousOn (fun _ : ℝ => j) U).div hd
    (fun t _ => (axialRadicand_positive (z t)).ne')

theorem sphericalPendulumAngularQuadrature_hasDerivAt (j : ℝ) (z : ℝ → AxialHeightDomain)
    {U : Set ℝ} (hU : IsOpen U) (hConn : OrdConnected U) (hZ : ContinuousOn z U)
    {t₀ t : ℝ} (ht₀ : t₀ ∈ U) (ht : t ∈ U) :
    HasDerivAt (sphericalPendulumAngularQuadrature j z t₀) (sphericalAngularSpeed j (z t).val) t := by
  let f : ℝ → ℝ := fun s => sphericalAngularSpeed j (z s).val
  have hc : ContinuousOn f U := sphericalAngularSpeed_continuousOn j z hZ
  have hi : IntervalIntegrable f volume t₀ t := (hc.mono (hConn.uIcc_subset ht₀ ht)).intervalIntegrable
  have hct : ContinuousAt f t := (hc t ht).continuousAt (hU.mem_nhds ht)
  exact intervalIntegral.integral_hasDerivAt_right hi (ContinuousOn.stronglyMeasurableAtFilter hU hc t ht) hct

theorem sphericalAngularSpeed_ne_zero {j : ℝ} (hj : j ≠ 0) (z : AxialHeightDomain) :
    sphericalAngularSpeed j z.val ≠ 0 := div_ne_zero hj (axialRadicand_positive z).ne'

#print axioms sphericalAngularSpeed_continuousOn
#print axioms sphericalPendulumAngularQuadrature_hasDerivAt
end CannasHarness.Smooth.Ch24HW18
