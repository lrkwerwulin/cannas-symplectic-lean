import CannasHarness.Chapter25ActualTorusGlobalAngularForm

/-! The globally assembled smooth native dt and its actual winding
pullback, at period 2π and winding (1,-2), on original bundle charts. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped ContDiff Manifold Topology
namespace CannasHarness.Chapter25ActualTorusGlobalAngularForm.Raw
open Chapter25ActualTorusWindingGauge Smooth.Chapter23NativeAddCircleAtlas

local notation "P" => (2*Real.pi)
local notation "HC" => (ModelProd ℝ (ModelProd ℝ ℝ))
local notation "IR" => (𝓘(ℝ,ℝ))
local notation "I3" => (ModelWithCorners.prod IR (ModelWithCorners.prod IR IR))
local notation "TT" => (AddCircle P × AddCircle P × AddCircle P)

theorem raw_global_angular_is_a_native_smooth_section :
    letI := actualAddCircleChartedSpace P Real.two_pi_pos
    letI : IsManifold I3 1 TT := actualNativeTotal_C1 P Real.two_pi_pos
    ContMDiff I3 (ModelWithCorners.prod I3 𝓘(ℝ, CoverTotal →L[ℝ] ℝ)) ∞
      (oneSection P Real.two_pi_pos (fiberAngularForm P Real.two_pi_pos).val) :=
  (fiberAngularForm P Real.two_pi_pos).property

theorem raw_global_angular_vertical_unit (z : TT) :
    (fiberAngularForm P Real.two_pi_pos).val z (1,0,0) = 1 :=
  fiberAngularForm_value_on_native_vertical_unit P Real.two_pi_pos z

theorem raw_global_pullback_as_native_forms :
    inverseWindingGlobalPullback P Real.two_pi_pos 1 (-2) =
      coordinateNativeOne P Real.two_pi_pos (fiberCovector-baseXCovector+(2 : ℝ) • baseYCovector) := by
  rw [inverseWinding_global_angular_identity]
  congr 1
  apply ContinuousLinearMap.ext
  intro v
  change v.1-(((1 : ℤ) : ℝ)*v.2.1+(((-2 : ℤ) : ℝ))*v.2.2) =
    v.1-v.2.1+(2 : ℝ)*v.2.2
  norm_num
  ring

theorem raw_angular_and_actual_pullback_flat_in_each_true_chart
    (z : TT) (x u v : CoverTotal) :
    letI := actualAddCircleChartedSpace P Real.two_pi_pos
    letI : IsManifold I3 1 TT := actualNativeTotal_C1 P Real.two_pi_pos
    x ∈ (chartAt HC z).target →
    chartExterior P Real.two_pi_pos z (fiberAngularForm P Real.two_pi_pos) x u v = 0 ∧
      chartExterior P Real.two_pi_pos z (inverseWindingGlobalPullback P Real.two_pi_pos 1 (-2)) x u v = 0 := by
  letI := actualAddCircleChartedSpace P Real.two_pi_pos
  letI : IsManifold I3 1 TT := actualNativeTotal_C1 P Real.two_pi_pos
  intro hx
  exact ⟨fiberAngularForm_flat_in_actual_charts P Real.two_pi_pos z x u v hx,
    inverseWinding_pullback_flat_in_actual_charts P Real.two_pi_pos 1 (-2) z x u v hx⟩

#print axioms raw_global_angular_is_a_native_smooth_section
#print axioms raw_global_angular_vertical_unit
#print axioms raw_global_pullback_as_native_forms
#print axioms raw_angular_and_actual_pullback_flat_in_each_true_chart
end CannasHarness.Chapter25ActualTorusGlobalAngularForm.Raw
