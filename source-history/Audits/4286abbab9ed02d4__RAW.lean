import CannasHarness.Chapter17ActualCoordinateHodgeStar

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Function
open CannasHarness.Ch17HodgeStar CannasHarness.Ch17ScalarHodge

theorem raw_Ch17_1_original_coordinate_Hodge_star_rule {d k l : ℕ}
    (h : k+l=d) (s : CoordSubset d k) :
    coordinateHodgeStar h (coordinateWedge s) =
      (Matrix.det (euclideanAxis ∘ orientedJoinedIndex h s (complementaryCoords h s))) •
        coordinateWedge (complementaryCoords h s) := by
  rw [coordinateHodgeStar_elementary_wedge,orderedComplementOrientation,allDegreeDet_eval]

theorem raw_Ch17_1_star_readout_on_all_true_alternating_forms {d k l : ℕ}
    (h : k+l=d) (α : CoordAlt d k) (s : CoordSubset d k) :
    coordinateHodgeStar h α (orderedCoordFrame (complementaryCoords h s)) =
      Matrix.det (euclideanAxis ∘ orientedJoinedIndex h s (complementaryCoords h s)) *
        α (orderedCoordFrame s) := by
  rw [coordinateHodgeStar_complement_readout,orderedComplementOrientation,allDegreeDet_eval]

#print axioms raw_Ch17_1_original_coordinate_Hodge_star_rule
#print axioms raw_Ch17_1_star_readout_on_all_true_alternating_forms
