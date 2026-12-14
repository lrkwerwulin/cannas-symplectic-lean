import CannasHarness.Chapter25ActualTorusWindingNative

/-! Native quotient checks for the literal radian winding (1,-2), with
no replacement of native mfderiv by an assumed single covering chart. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff Manifold
namespace CannasHarness.Chapter25ActualTorusWindingNative.Raw
open Chapter25ActualTorusWindingGauge Smooth.Chapter23NativeAddCircleAtlas

local notation "P" => (2*Real.pi)
local notation "IR" => (𝓘(ℝ,ℝ))
local notation "I3" => (ModelWithCorners.prod IR (ModelWithCorners.prod IR IR))
local notation "TT" => (AddCircle P × AddCircle P × AddCircle P)

theorem raw_actual_radian_diffeomorphism_smooth_both_ways :
    letI := actualAddCircleChartedSpace P Real.two_pi_pos
    ContMDiff I3 I3 ∞ (windingGaugeHomeomorph P 1 (-2) : TT → TT) ∧
    ContMDiff I3 I3 ∞ ((windingGaugeHomeomorph P 1 (-2)).symm : TT → TT) :=
  ⟨actualWindingGauge_nativeSmooth P Real.two_pi_pos 1 (-2),
    actualWindingGauge_inverse_nativeSmooth P Real.two_pi_pos 1 (-2)⟩

theorem raw_native_chart_is_the_actual_quotient (z : TT) (τ x y : ℝ) :
    letI := actualAddCircleChartedSpace P Real.two_pi_pos
    (extChartAt I3 z).symm (τ,x,y) =
      ((τ : AddCircle P),(x : AddCircle P),(y : AddCircle P)) :=
  nativeExtChartInverse_is_totalClass P Real.two_pi_pos z (τ,x,y)

theorem raw_mfderiv_native_shear (z : TT) (dτ dx dy : ℝ) :
    letI := actualAddCircleChartedSpace P Real.two_pi_pos
    (mfderiv I3 I3 ((windingGaugeHomeomorph P 1 (-2)).symm : TT → TT) z) (dτ,dx,dy) =
      (dτ-dx+2*dy,dx,dy) := by
  letI := actualAddCircleChartedSpace P Real.two_pi_pos
  rw [actualWindingGauge_inverse_mfderiv P Real.two_pi_pos 1 (-2)]
  apply Prod.ext
  · change dτ-(((1 : ℤ) : ℝ)*dx+(((-2 : ℤ) : ℝ))*dy) = dτ-dx+2*dy
    norm_num
    ring
  · rfl

theorem raw_native_connection_covector_at_any_point (z : TT) (dτ dx dy : ℝ) :
    letI := actualAddCircleChartedSpace P Real.two_pi_pos
    ((nativeDt P Real.two_pi_pos ((windingGaugeHomeomorph P 1 (-2)).symm z)).comp
      (mfderiv I3 I3 ((windingGaugeHomeomorph P 1 (-2)).symm : TT → TT) z)) (dτ,dx,dy) =
      dτ-dx+2*dy := by
  letI := actualAddCircleChartedSpace P Real.two_pi_pos
  rw [actual_native_inverseGauge_covector_pullback P Real.two_pi_pos 1 (-2)]
  change dτ-(((1 : ℤ) : ℝ)*dx+(((-2 : ℤ) : ℝ))*dy) = _
  norm_num
  ring

#print axioms raw_actual_radian_diffeomorphism_smooth_both_ways
#print axioms raw_native_chart_is_the_actual_quotient
#print axioms raw_mfderiv_native_shear
#print axioms raw_native_connection_covector_at_any_point
end CannasHarness.Chapter25ActualTorusWindingNative.Raw
