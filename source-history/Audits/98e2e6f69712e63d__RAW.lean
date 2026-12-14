import CannasHarness.Chapter25ActualTorusHorizontalLiftUniqueness

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set
open scoped ContDiff Manifold
namespace CannasHarness.RAW.Chapter25ActualTorusHorizontalLiftUniqueness
open CannasHarness.Chapter25ActualTorusWindingGauge
open CannasHarness.Chapter25ActualTorusGlobalAngularForm
open CannasHarness.Chapter25ActualTorusAngularPeriods
open CannasHarness.Chapter25ActualTorusHorizontalLiftUniqueness
open CannasHarness.Smooth.Chapter23NativeAddCircleAtlas

local notation "IR" => (𝓘(ℝ,ℝ))
local notation "IT" => (ModelWithCorners.prod IR (ModelWithCorners.prod IR IR))
local notation "P" => (2*Real.pi)
private theorem hP : 0 < P := mul_pos (by norm_num) Real.pi_pos

/-- The original (1,-2) radian y-winding, tested against any competing
native C¹ lift with only closed-interval regularity. -/
theorem raw_radian_y_winding_unique_and_endpoint (a : CoverTotal) (γ : ℝ → Total P) :
    letI := actualAddCircleChartedSpace P hP
    ContMDiffOn IR IT 1 γ (Icc 0 P) →
    (∀ t ∈ Ioo 0 P, nativeCurveRate P hP (inverseWindingGlobalPullback P hP 1 (-2)) γ t = 0) →
    (∀ t ∈ Icc 0 P, (γ t).2 = (nativeStraightRun P a (0,0,1) t).2) →
    γ 0 = totalClass P a →
    Set.EqOn γ (liftedWinding P 1 (-2) a 0 1) (Icc 0 P) ∧ γ P = γ 0 := by
  letI := actualAddCircleChartedSpace P hP
  intro hC hH hB hInit
  have hB' : ∀ t ∈ Icc 0 P, (γ t).2 =
      (nativeStraightRun P a (0,((0 : ℤ) : ℝ),((1 : ℤ) : ℝ)) t).2 := by
    simpa only [Int.cast_zero,Int.cast_one] using hB
  exact ⟨actual_affine_base_winding_lift_unique P hP 1 (-2) a 0 1 γ hC hH hB' hInit,
    actual_affine_base_winding_lift_returns P hP 1 (-2) a 0 1 γ hC hH hB' hInit⟩

#print axioms raw_radian_y_winding_unique_and_endpoint
end CannasHarness.RAW.Chapter25ActualTorusHorizontalLiftUniqueness
