import CannasHarness.Chapter17ActualSPDOrthonormalCoordinates
import CannasHarness.Chapter17ActualVariableMetricHodgePairingOverlap

/-! Full positive definiteness of the same actual Hodge pairing at
a coordinate point, not an assertion about the global integral. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

noncomputable section
open scoped Matrix

namespace CannasHarness.Ch17HodgeStar
open Ch17ScalarHodge

variable {d k l : ℕ}

theorem coordinateMetricPointwisePairing_one (a b : CoordAlt d k) :
    coordinateMetricPointwisePairing (1 : RealMetricMatrix d) a b =
      actualHodgePointwisePairing a b := by
  have hu : IsUnit ((1 : RealMetricMatrix d).det) := by simp
  have hi : (1 : RealMetricMatrix d)⁻¹ = 1 := by
    simpa only [Matrix.one_mul] using Matrix.mul_nonsing_inv (1 : RealMetricMatrix d) hu
  rw [coordinateMetricPointwisePairing,hi,hodgeRowPull_one]

private theorem nonzero_coord_degree_le (a : CoordAlt d k) (ha : a ≠ 0) : k ≤ d := by
  by_contra! h
  apply ha
  apply coordinateAlt_ext_ordered_frame
  intro s
  have hc := Finset.card_le_card (Finset.subset_univ s.val)
  rw [s.property,Finset.card_univ,Fintype.card_fin] at hc
  exact (Nat.not_lt_of_ge hc h).elim

theorem hodgeRowPull_ne_zero_of_det_ne_zero (A : RealMetricMatrix d) (hA : A.det ≠ 0)
    (a : CoordAlt d k) (ha : a ≠ 0) : hodgeRowPull A k a ≠ 0 := by
  intro hz
  apply ha
  have he := congrArg (hodgeRowPull A⁻¹ k) hz
  rw [hodgeRowPull_comp_actual,Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA),
    hodgeRowPull_one,map_zero] at he
  exact he

/-- For all actual real alternating forms, not just decomposable ones,
the given metric pairing has a strictly positive square off zero. -/
theorem coordinateMetricPointwisePairing_pos (G : RealMetricMatrix d) (hG : PositiveCoordinateMetric G)
    (a : CoordAlt d k) (ha : a ≠ 0) :
    0 < coordinateMetricPointwisePairing G a a := by
  obtain ⟨A,hA,horth⟩ := actualSPD_exists_positive_orthonormal_rows G hG
  have h : k+(d-k)=d := by have hh := nonzero_coord_degree_le a ha; omega
  have hp := coordinateMetricPointwisePairing_pull h A G hA hG a a
  rw [horth,coordinateMetricPointwisePairing_one] at hp
  rw [← hp]
  exact actualHodgePointwisePairing_pos _ (hodgeRowPull_ne_zero_of_det_ne_zero A hA.ne' a ha)

theorem coordinateMetricPointwisePairing_self_zero_iff (G : RealMetricMatrix d)
    (hG : PositiveCoordinateMetric G) (a : CoordAlt d k) :
    coordinateMetricPointwisePairing G a a = 0 ↔ a = 0 := by
  constructor
  · intro haz
    by_contra h
    exact (coordinateMetricPointwisePairing_pos G hG a h).ne' haz
  · rintro rfl
    rw [← coordinateMetricPointwisePairingRight_apply,map_zero]

theorem coordinateMetricPointwisePairing_self_nonneg (G : RealMetricMatrix d)
    (hG : PositiveCoordinateMetric G) (a : CoordAlt d k) :
    0 ≤ coordinateMetricPointwisePairing G a a := by
  by_cases h : a=0
  · rw [(coordinateMetricPointwisePairing_self_zero_iff G hG a).mpr h]
  · exact (coordinateMetricPointwisePairing_pos G hG a h).le

theorem actualTopWedge_metricStar_self_positive_on_axes (h : k+l=d)
    (G : RealMetricMatrix d) (hG : PositiveCoordinateMetric G) (a : CoordAlt d k) (ha : a ≠ 0) :
    0 < actualTopWedge h a (coordinateMetricStar h G a) euclideanAxis := by
  rw [actualTopWedge_metricStar_is_pairing_volume,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,actualCoordinateMetricVolume_axes]
  exact mul_pos (coordinateMetricPointwisePairing_pos G hG a ha)
    (Real.sqrt_pos_of_pos (coordinateMetric_det_positive G hG))

#print axioms coordinateMetricPointwisePairing_one
#print axioms hodgeRowPull_ne_zero_of_det_ne_zero
#print axioms coordinateMetricPointwisePairing_pos
#print axioms coordinateMetricPointwisePairing_self_zero_iff
#print axioms coordinateMetricPointwisePairing_self_nonneg
#print axioms actualTopWedge_metricStar_self_positive_on_axes
end CannasHarness.Ch17HodgeStar
