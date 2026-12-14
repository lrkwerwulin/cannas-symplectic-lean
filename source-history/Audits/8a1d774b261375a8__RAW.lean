import CannasHarness.Chapter17ActualCoordinateHodgeStarSquare

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open CannasHarness.Ch17HodgeStar

theorem raw_Ch17_1_square_in_literal_complementary_dimensions (k l : ℕ)
    (α : CoordAlt (k+l) k) :
    coordinateHodgeStar (Nat.add_comm l k)
      (coordinateHodgeStar (rfl : k+l=k+l) α) = (-1 : ℝ)^(k*l) • α :=
  coordinateHodgeStar_square rfl α

theorem raw_Ch17_1_square_is_negative_in_degree_one_on_plane
    (α : CoordAlt 2 1) (v : Fin 1 → CoordSpace 2) :
    coordinateHodgeStar (rfl : 1+1=2) (coordinateHodgeStar (rfl : 1+1=2) α) v =
      -(α v) := by
  rw [coordinateHodgeStar_square (k:=1) (l:=1) (d:=2) rfl α,
    ContinuousAlternatingMap.smul_apply,smul_eq_mul]
  norm_num

theorem raw_Ch17_1_square_is_identity_in_zero_dimension (α : CoordAlt 0 0) :
    coordinateHodgeStar (rfl : 0+0=0) (coordinateHodgeStar (rfl : 0+0=0) α) =
      α := by
  simpa using coordinateHodgeStar_square (k:=0) (l:=0) (d:=0) rfl α

#print axioms raw_Ch17_1_square_in_literal_complementary_dimensions
#print axioms raw_Ch17_1_square_is_negative_in_degree_one_on_plane
#print axioms raw_Ch17_1_square_is_identity_in_zero_dimension
