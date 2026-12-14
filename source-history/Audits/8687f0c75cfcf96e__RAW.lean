import CannasHarness.Chapter17ActualFlatHodgeLaplacianStar

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_printed_codifferential_actual_derivative {d k l : ℕ}
    (h : (k+1)+l=d) (α : CoordField d (k+1)) (x : CoordSpace d) :
    frameCodifferential h α x =
      (-1 : ℝ)^(d*((k+1)+1)+1) •
        coordinateHodgeStar (mirrorEdgeDegree h)
          (ContinuousAlternatingMap.alternatizeUncurryFin
            (fderiv ℝ (fun y => coordinateHodgeStar h (α y)) x)) := rfl

theorem raw_Ch17_1_flat_Laplacian_star_exercise {d k l : ℕ}
    (h : k+l=d) (α : CoordField d k) (x : CoordSpace d) :
    frameLaplacian ((Nat.add_comm l k).trans h) (fun y => coordinateHodgeStar h (α y)) x =
      coordinateHodgeStar h (frameLaplacian h α x) :=
  congrFun (frameLaplacian_frameStar_commutes h α) x

theorem raw_Ch17_1_zero_dimensional_Laplacian (α : CoordField 0 0) :
    frameLaplacian (rfl : 0+0=0) α = 0 := by
  simp [frameLaplacian,frameIncoming,frameOutgoing]

#print axioms raw_Ch17_1_printed_codifferential_actual_derivative
#print axioms raw_Ch17_1_flat_Laplacian_star_exercise
#print axioms raw_Ch17_1_zero_dimensional_Laplacian
