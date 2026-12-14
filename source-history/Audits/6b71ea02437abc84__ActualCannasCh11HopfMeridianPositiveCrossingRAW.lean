import CannasHarness.Chapter11ActualHopfMeridianPositiveCrossing

/-! Literal independent checks for the standard-coordinate Hopf pair,
the same oriented embedded disk and its positive crossing. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000

noncomputable section
open Set Topology
open CannasHarness.Smooth
open Ch11OriginalHopfPositive Ch11ActualHopfMeridian

theorem auditActualStandardCoordinateHopfPairDisjoint :
    Disjoint (range (actualCoordinateHopfCurve false)) (range (actualCoordinateHopfCurve true)) := by
  rw [actual_coordinate_first_hopf_fiber_image,actual_coordinate_second_hopf_fiber_image,Set.disjoint_left]
  rintro p ⟨h2,h3⟩ ⟨h0,h1⟩
  have hR : actualSquaredRadius p.1=1 := by
    rw [actual_radius_squared_is_real_euclidean,actual_unit_sphere_norm,one_pow]
  unfold actualSquaredRadius at hR
  rw [Fin.sum_univ_four,h0,h1,h2,h3] at hR
  norm_num at hR

theorem auditActualStandardCoordinateHopfOriginalReebDerivatives (j : Bool) (t : ℝ) :
    Function.Periodic (actualCoordinateHopfCurve j) Real.pi ∧
    HasDerivAt (fun y => (actualCoordinateHopfCurve j y).1)
      (originalHopfField (actualCoordinateHopfCurve j t)) t ∧
    originalHopfField (actualCoordinateHopfCurve j t) ≠ 0 :=
  ⟨actual_coordinate_hopf_curves_have_period_pi j,
    actual_coordinate_hopf_curves_have_true_hopf_speed j t,
    actual_coordinate_hopf_curves_are_regular j t⟩

theorem auditActualStandardHopfEmbeddedMeridianBoundary :
    IsCompact actualMeridianDisc ∧
    IsEmbedding (fun u : actualMeridianDisc => actualMeridianSurface u) ∧
    actualMeridianSurface '' frontier actualMeridianDisc = range (actualCoordinateHopfCurve true) := by
  rw [actual_coordinate_second_hopf_fiber_image]
  exact ⟨actual_meridian_disc_compact,actual_meridian_disc_is_embedding,
    actual_meridian_frontier_image_is_second_coordinate_fiber⟩

theorem auditActualStandardHopfMeridianGeometricSign :
    (actualMeridianSurface '' actualMeridianDisc) ∩ range (actualCoordinateHopfCurve false) =
      {actualHopfMeridianCrossing} ∧
    actualHopfMeridianCrossing ∈ actualMeridianSurface '' interior actualMeridianDisc ∧
    Matrix.det (actualHopfMeridianCrossingFrame actualHopfMeridianCrossing) = 8 ∧
    actualHopfMeridianSignedIntersectionCount = 1 :=
  ⟨actual_hopf_meridian_intersection_set_singleton,
    actual_hopf_meridian_crossing_is_from_disc_interior,
    actual_hopf_meridian_crossing_signed_determinant,
    actual_hopf_meridian_signed_geometric_count_eq_one⟩

#print axioms auditActualStandardCoordinateHopfPairDisjoint
#print axioms auditActualStandardCoordinateHopfOriginalReebDerivatives
#print axioms auditActualStandardHopfEmbeddedMeridianBoundary
#print axioms auditActualStandardHopfMeridianGeometricSign
