import CannasHarness.Chapter11ActualS3ClosedTwoChartExactness

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4100000

noncomputable section
namespace ActualCannasCh11P65ClosedTwoChartExactnessRAW
open CannasHarness.Smooth.Ch11ActualS3PrimitiveCoordinates
open CannasHarness.Smooth.Ch11ActualS3RadialTwo
open CannasHarness.Smooth.Ch11ActualS3Stereo
open Set
open scoped ContDiff

theorem actual_chart_ambient_cannas_p65_literal_closed_two
    (Ω₁ Ω₂ : X → AltTwo)
    (h₁ : ContDiff ℝ ∞ Ω₁) (h₂ : ContDiff ℝ ∞ Ω₂)
    (hc₁ : ∀ x, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ Ω₁ x) = 0)
    (hc₂ : ∀ y, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ Ω₂ y) = 0)
    (hcomp : ∀ p : S3, p ∈ actualNorth.source → p ∈ actualSouth.source →
      ∀ u : Fin 2 → X,
        Ω₁ (actualNorth p) u = Ω₂ (actualSouth p)
          (fun i => fderiv ℝ
            (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X) (actualNorth p) (u i))) :
    ∃ A B : X → Cov, ContDiff ℝ ∞ A ∧ ContDiff ℝ ∞ B ∧
      (∀ x, actualCoordinateExterior A x = Ω₁ x) ∧
      (∀ y, actualCoordinateExterior B y = Ω₂ y) ∧
      ∀ p : S3, p ∈ actualNorth.source → p ∈ actualSouth.source →
        A (actualNorth p) =
          (B (actualSouth p)).comp (fderiv ℝ
            (actualStereoSwitch 1 actualNorthSign actualSouthSign : X → X) (actualNorth p)) := by
  let P := actual_closed_s3_two_chart_primitive_no_auxiliary_inputs
    1 actualNorthSign actualSouthSign
    (Ω₁ := Ω₁) (Ω₂ := Ω₂) ⟨h₁,h₂,hc₁,hc₂,hcomp⟩
  exact ⟨P.first,P.second,P.first_smooth,P.second_smooth,P.first_exterior,
    P.second_exterior,P.same_sphere_overlap⟩

theorem actual_chart_ambient_d_squared_literal {A : X → Cov}
    (hA : ContDiff ℝ ∞ A) (x : X) :
    ContinuousAlternatingMap.alternatizeUncurryFin
      (fderiv ℝ (fun y => ContinuousAlternatingMap.alternatizeUncurryFin
        (fderiv ℝ (covToActualOne ∘ A) y)) x) = 0 :=
  actual_coordinate_exterior_one_is_closed hA x

theorem actual_exterior_data_from_true_north_south_primitive_pair
    {Ω₁ Ω₂ : X → AltTwo}
    (P : ActualSmoothPrimitiveChartPair 1 actualNorthSign actualSouthSign Ω₁ Ω₂) :
    ContDiff ℝ ∞ Ω₁ ∧ ContDiff ℝ ∞ Ω₂ ∧
      (∀ x, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ Ω₁ x) = 0) ∧
      (∀ y, ContinuousAlternatingMap.alternatizeUncurryFin (fderiv ℝ Ω₂ y) = 0) ∧
      actualTwoFormsAgreeAcrossTrueSphere 1 actualNorthSign actualSouthSign Ω₁ Ω₂ := by
  have h := actual_primitive_chart_pair_has_smooth_closed_two_chart_data P
  exact ⟨h.first_smooth,h.second_smooth,h.first_closed,h.second_closed,h.true_overlap⟩

#print axioms actual_chart_ambient_cannas_p65_literal_closed_two
#print axioms actual_chart_ambient_d_squared_literal
#print axioms actual_exterior_data_from_true_north_south_primitive_pair
end ActualCannasCh11P65ClosedTwoChartExactnessRAW
