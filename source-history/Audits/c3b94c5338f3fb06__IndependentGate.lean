import CannasHarness.Chapter30ActualBookEuclideanRectangleMarginal

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle.RawAudit

theorem raw_literal_ambient_standard_frame_and_exact_product_volume (n : ℕ) :
    Measure.map (bookAmbientAngleClockCoordinates n)
      (volume : Measure (EuclideanSpace ℝ (Fin (2*(n+1)))))=
      (((volume : Measure (EuclideanSpace ℝ (Fin (2*n)))).prod (volume : Measure ℝ)).prod
        (volume : Measure ℝ)) ∧
    ∀ j : Fin (2*(n+1)), bookAmbientAngleClockCoordinates n (EuclideanSpace.single j (1:ℝ)) =
      match bookAmbientAngleClockIndex n j with
      | Sum.inl i => ((EuclideanSpace.single i (1:ℝ),0),0)
      | Sum.inr i => if i=0 then ((0,1),0) else ((0,0),1) :=
  ⟨(actual_book_ambient_angle_clock_volume n).map_eq,actual_book_ambient_angle_clock_standard_column n⟩

theorem raw_literal_ambient_borel_rectangle_integral (n : ℕ)
    (A : Set (EuclideanSpace ℝ (Fin (2*n)))) (T : Set ℝ)
    (hA : MeasurableSet A) (hT : MeasurableSet T)
    (w : EuclideanSpace ℝ (Fin (2*n))×ℝ→ℝ≥0∞) (hw : Measurable w) :
    (∫⁻ y in bookAmbientAngleClockCoordinates n ⁻¹' ((A×ˢIoo 0 1)×ˢT),
      w ((bookAmbientAngleClockCoordinates n y).1.1,(bookAmbientAngleClockCoordinates n y).2) ∂volume) =
      ∫⁻ t in T, ∫⁻ x in A, w (x,t) ∂volume ∂volume :=
  actual_book_ambient_angle_clock_rectangle_marginal n A T hA hT w hw

#print axioms raw_literal_ambient_standard_frame_and_exact_product_volume
#print axioms raw_literal_ambient_borel_rectangle_integral
end CannasHarness.Smooth.Ch30BookCircle.RawAudit
