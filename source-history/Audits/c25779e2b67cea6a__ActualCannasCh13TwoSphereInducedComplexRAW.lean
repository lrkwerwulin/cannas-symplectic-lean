import CannasHarness.Chapter13ActualS2SmoothInducedJ

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section
open Set Bundle
open scoped ContDiff Manifold Topology
namespace ActualCannasCh13TwoSphereInducedComplexRAW

open CannasHarness.Chapter13ActualTwoSphere
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart
open CannasHarness.Chapter29LiteralBookRoundSphereOppositeCharts
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

abbrev S2 := Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local instance : ChartedSpace ℂ S2 := bookRoundSphereChartedSpace
local notation "IR" => 𝓘(ℝ,ℂ)
local notation "IC" => 𝓘(ℂ,ℂ)
local instance : IsManifold IR ∞ S2 := bookRoundSphere_real_isManifold

theorem printed_p76_actual_two_sphere_complex_and_almost_complex :
    IsManifold IC ∞ S2 ∧
    ∃ J : ∀ x : S2, TangentSpace IR x →L[ℝ] TangentSpace IR x,
      (∀ (x : S2) (v : TangentSpace IR x), J x (J x v) = -v) ∧
      ContMDiff IR (ModelWithCorners.prod IR 𝓘(ℝ,ℂ →L[ℝ] ℂ)) ∞
        (fun x : S2 => (Bundle.TotalSpace.mk' (ℂ →L[ℝ] ℂ) x (J x) : ActualS2EndTotal)) ∧
      ContMDiff (ModelWithCorners.prod IR 𝓘(ℝ,ℂ)) (ModelWithCorners.prod IR 𝓘(ℝ,ℂ)) ∞
        (fun u : TangentBundle IR S2 =>
          (Bundle.TotalSpace.mk' ℂ u.1 (J u.1 u.2) : TangentBundle IR S2)) ∧
      ∀ e : OpenPartialHomeomorph S2 ℂ, e ∈ atlas ℂ S2 →
        ContMDiffOn IR IR ∞ e e.source ∧ ContMDiffOn IR IR ∞ e.symm e.target ∧
        ∀ x ∈ e.source, ∀ v : TangentSpace IR x,
          mfderiv IR IR e x (J x v) = @HMul.hMul ℂ ℂ ℂ inferInstance Complex.I (mfderiv IR IR e x v) := by
  exact ⟨actual_s2_complex_atlas_induces_smooth_native_J.1,
    actualS2NativeJ, actual_s2_native_J_square, actual_s2_native_J_section_smooth,
    actual_s2_native_J_total_smooth, actual_s2_complex_atlas_induces_smooth_native_J.2⟩

theorem printed_p76_both_literal_pole_charts (x : S2) (v : TangentSpace IR x) :
    (x ∈ bookNorthSphereChart.source →
      mfderiv IR IR bookNorthSphereChart x (actualS2NativeJ x v) =
        @HMul.hMul ℂ ℂ ℂ inferInstance Complex.I (mfderiv IR IR bookNorthSphereChart x v)) ∧
    (x ∈ bookSouthSphereChart.source →
      mfderiv IR IR bookSouthSphereChart x (actualS2NativeJ x v) =
        @HMul.hMul ℂ ℂ ℂ inferInstance Complex.I (mfderiv IR IR bookSouthSphereChart x v)) := by
  exact ⟨fun hx => actual_s2_chart_induces_native_J bookNorthSphereChart (Or.inl rfl) x hx v,
    fun hx => actual_s2_chart_induces_native_J bookSouthSphereChart (Or.inr rfl) x hx v⟩

#print axioms printed_p76_actual_two_sphere_complex_and_almost_complex
#print axioms printed_p76_both_literal_pole_charts
end ActualCannasCh13TwoSphereInducedComplexRAW
