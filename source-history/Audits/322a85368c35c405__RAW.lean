import CannasHarness.Chapter17ActualHodgeOrientedPairing

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function
open scoped BigOperators
open CannasHarness.Ch17HodgeStar CannasHarness.Ch17ScalarHodge

theorem raw_Ch17_1_actual_signed_shuffle {d k l : ℕ} (h : k+l=d)
    (α : CoordAlt d k) (β : CoordAlt d l) (v : Fin d → CoordSpace d) :
    actualTopWedge h α β v =
      ∑ s : CoordSubset d k, (Matrix.det
        (euclideanAxis ∘ orientedJoinedIndex h s (complementaryCoords h s))) *
          α (v ∘ orderedCoordIndex s) * β (v ∘ orderedCoordIndex (complementaryCoords h s)) := by
  simpa only [orderedComplementOrientation,allDegreeDet_eval] using
    actualTopWedge_signed_shuffle h α β v

theorem raw_Ch17_1_oriented_actual_pairing {d k l : ℕ} (h : k+l=d)
    (α β : CoordAlt d k) (v : Fin d → CoordSpace d) :
    actualTopWedge h α (coordinateHodgeStar h β) v =
      (∑ s : CoordSubset d k, α (orderedCoordFrame s) * β (orderedCoordFrame s)) *
        (Matrix.det v : ℝ) := by
  rw [actualTopWedge_star_is_pairing_volume,actualHodgePointwisePairing,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul,allDegreeDet_eval]

theorem raw_Ch17_1_nonzero_form_positive_actual_top_coefficient {d k l : ℕ} (h : k+l=d)
    (α : CoordAlt d k) (hn : α ≠ 0) :
    0 < actualTopWedge h α (coordinateHodgeStar h α) euclideanAxis := by
  rw [actualTopWedge_star_is_pairing_volume,ContinuousAlternatingMap.smul_apply,
    smul_eq_mul,allDegreeDet_euclidean_axes,mul_one]
  exact actualHodgePointwisePairing_pos α hn

#print axioms raw_Ch17_1_actual_signed_shuffle
#print axioms raw_Ch17_1_oriented_actual_pairing
#print axioms raw_Ch17_1_nonzero_form_positive_actual_top_coefficient
