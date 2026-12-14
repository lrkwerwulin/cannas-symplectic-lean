import CannasHarness.Chapter13ActualS6NativeSmoothJ

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter13ActualSixSphere
namespace RawCannas13ActualS6AlmostComplex

local instance : ChartedSpace ActualS6Model ActualS6 := actualS6StereoChartedSpace
local notation "IS6" => 𝓘(ℝ,ActualS6Model)
local notation "ITS6" => ModelWithCorners.prod IS6 𝓘(ℝ,ActualS6Model)
local notation "IES6" => ModelWithCorners.prod IS6 𝓘(ℝ,ActualS6EndModel)
local instance : IsManifold IS6 ∞ ActualS6 := actual_s6_stereo_isManifold

/-- Literal original S⁶ existence, using the genuine stereographic smooth manifold
and the true Mathlib tangent and Hom bundles. -/
theorem printed_p76_actual_six_sphere_almost_complex :
    ∃ J : ∀ x : Metric.sphere (0 : E7) 1,
        TangentSpace IS6 x →L[ℝ] TangentSpace IS6 x,
      (∀ x v, J x (J x v) = -v) ∧
      ContMDiff IS6 IES6 ∞
        (fun x => (Bundle.TotalSpace.mk' ActualS6EndModel x (J x) : ActualS6NativeEndTotal)) ∧
      ContMDiff ITS6 ITS6 ∞
        (fun v : TangentBundle IS6 ActualS6 =>
          (Bundle.TotalSpace.mk' ActualS6Model v.1 (J v.1 v.2) : ActualS6NativeTangentBundle)) :=
  ⟨actualS6NativeJ, actual_s6_native_J_square,
    actual_s6_native_J_section_smooth, actual_s6_native_J_total_smooth⟩

theorem printed_p76_actual_six_sphere_intertwines (x : Metric.sphere (0 : E7) 1)
    (v : TangentSpace IS6 x) :
    actualS6InclusionDerivative x (actualS6NativeJ x v) =
      actualCrossSeven (x : E7) (actualS6InclusionDerivative x v) :=
  actual_s6_native_J_intertwines x v

theorem printed_p76_actual_tangent_selfmap_square (v : TangentBundle IS6 ActualS6) :
    actualS6NativeJTotal (actualS6NativeJTotal v) =
      Bundle.TotalSpace.mk' ActualS6Model v.1 (-v.2) :=
  actual_s6_native_J_total_square v

#print axioms printed_p76_actual_six_sphere_almost_complex
#print axioms printed_p76_actual_six_sphere_intertwines
#print axioms printed_p76_actual_tangent_selfmap_square
end RawCannas13ActualS6AlmostComplex
