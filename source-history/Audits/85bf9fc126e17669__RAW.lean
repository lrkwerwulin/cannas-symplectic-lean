import CannasHarness.Chapter17ActualHodgePositiveFrame

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open scoped Matrix
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_metric_and_volume_characterization {d k l : ℕ} (h : k+l=d)
    (u : Fin k → CoordSpace d) (v : Fin l → CoordSpace d) :
    coordinateHodgeStar h (metricGramWedge u) v =
      (Matrix.det (hodgeJoinedFrame h u v) : ℝ) := by
  rw [coordinateHodgeStar_metric_volume,metricVolumeTail_eval,allDegreeDet_eval]

theorem raw_Ch17_1_two_positive_orthonormal_frames_give_same_star {d k l : ℕ}
    (h : k+l=d) (u w : Fin d → CoordSpace d)
    (hu : ∀ i j : Fin d, u i ⬝ᵥ u j = if i=j then 1 else 0)
    (hw : ∀ i j : Fin d, w i ⬝ᵥ w j = if i=j then 1 else 0)
    (pu : 0 < allDegreeDet d u) (pw : 0 < allDegreeDet d w) (α : CoordAlt d k) :
    starInActualRowFrame (u : Matrix (Fin d) (Fin d) ℝ) h α =
      starInActualRowFrame (w : Matrix (Fin d) (Fin d) ℝ) h α := by
  rw [starInActualOrthonormalFrame_eq_standard u hu pu h,
    starInActualOrthonormalFrame_eq_standard w hw pw h]

#print axioms raw_Ch17_1_metric_and_volume_characterization
#print axioms raw_Ch17_1_two_positive_orthonormal_frames_give_same_star
