import CannasHarness.Chapter11ActualCharacteristicResidualLinearAlgebra
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! Literal continuous linear plane maps from their two columns, and
the quadrant-safe waypoint for the first column. The norm is the actual
Fin 2 function-space norm, not an assumed Euclidean norm. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6100000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent

local notation "P" => ActualSurfaceCoord
local notation "e" => actualSurfaceBasis

def actualSurfaceLinearColumns (u v : P) : P →L[ℝ] P :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).smulRight u +
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).smulRight v

theorem actual_surface_two_columns_apply (u v z : P) :
    actualSurfaceLinearColumns u v z = z 0 • u + z 1 • v := rfl

theorem actual_surface_two_columns_continuous {Y : Type*} [TopologicalSpace Y]
    {u v : Y → P} (hu : Continuous u) (hv : Continuous v) :
    Continuous (fun y => actualSurfaceLinearColumns (u y) (v y)) := by
  let π (i : Fin 2) : P →L[ℝ] ℝ := ContinuousLinearMap.proj i
  let A (i : Fin 2) := ContinuousLinearMap.smulRightL ℝ P P (π i)
  have hA (i : Fin 2) (x : P) : A i x = (π i).smulRight x := by
    ext z j
    rfl
  have hh : Continuous (fun y => A 0 (u y) + A 1 (v y)) :=
    ((A 0).continuous.comp hu).add ((A 1).continuous.comp hv)
  simpa only [hA,π,actualSurfaceLinearColumns] using hh

theorem actual_surface_two_columns_at_zero_basis (u v : P) :
    actualSurfaceLinearColumns u v (e 0) = u := by
  rw [actual_surface_two_columns_apply,actual_surface_basis_at_coordinate,
    actual_surface_basis_at_coordinate,if_pos rfl,if_neg (by decide : (1 : Fin 2) ≠ 0),
    one_smul,zero_smul,add_zero]

theorem actual_surface_two_columns_at_one_basis (u v : P) :
    actualSurfaceLinearColumns u v (e 1) = v := by
  rw [actual_surface_two_columns_apply,actual_surface_basis_at_coordinate,
    actual_surface_basis_at_coordinate,if_neg (by decide : (0 : Fin 2) ≠ 1),if_pos rfl,
    zero_smul,one_smul,zero_add]

theorem actual_surface_two_columns_exact_det (u v : P) :
    (actualSurfaceLinearColumns u v).det = u 0 * v 1 - v 0 * u 1 := by
  let D := actualSurfaceLinearColumns u v
  have h := actual_surface_derivative_det_is_true_pivot_minor D (0 : Fin 2)
  change D.det = D (e 0) 0 * D (e (actualCharacteristicOtherCoord 0)) (actualCharacteristicOtherCoord 0) -
    D (e (actualCharacteristicOtherCoord 0)) 0 * D (e 0) (actualCharacteristicOtherCoord 0) at h
  rw [show actualCharacteristicOtherCoord (0 : Fin 2) = 1 by decide] at h
  simpa only [D,actual_surface_two_columns_at_zero_basis,actual_surface_two_columns_at_one_basis] using h

theorem actual_surface_two_columns_recover (D : P →L[ℝ] P) :
    actualSurfaceLinearColumns (D (e 0)) (D (e 1)) = D := by
  ext z j
  have h := congrArg D (actual_surface_coordinate_expansion z)
  rw [map_add,map_smul,map_smul] at h
  exact congrFun h j

def actualSurfacePositiveQuarterTurn (u : P) : P := ![-u 1, u 0]

theorem actual_surface_positive_quarter_turn_continuous : Continuous actualSurfacePositiveQuarterTurn := by
  apply continuous_pi
  intro j
  fin_cases j
  · exact (continuous_apply (1 : Fin 2)).neg
  · exact continuous_apply (0 : Fin 2)

theorem actual_surface_positive_quarter_turn_e0 : actualSurfacePositiveQuarterTurn (e 0) = e 1 := by
  funext j
  fin_cases j
  · change -(e 0) 1 = (e 1) 0
    rw [actual_surface_basis_at_coordinate,actual_surface_basis_at_coordinate,
      if_neg (by decide : (0 : Fin 2) ≠ 1),if_neg (by decide : (1 : Fin 2) ≠ 0),neg_zero]
  · change (e 0) 0 = (e 1) 1
    rw [actual_surface_basis_at_coordinate,actual_surface_basis_at_coordinate,if_pos rfl,if_pos rfl]

def actualSurfaceSignedDetScalar (D : P →L[ℝ] P) : ℝ :=
  if 0 < D.det then 1 else -1

theorem actual_surface_signed_det_scalar_square (D : P →L[ℝ] P) :
    actualSurfaceSignedDetScalar D ^ 2 = 1 := by
  unfold actualSurfaceSignedDetScalar
  split <;> norm_num

theorem actual_surface_signed_det_scalar_positive (D : P →L[ℝ] P) (hD : D.det ≠ 0) :
    0 < actualSurfaceSignedDetScalar D * D.det := by
  unfold actualSurfaceSignedDetScalar
  split
  · simpa only [one_mul]
  · rename_i h
    rw [neg_one_mul,neg_pos]
    exact lt_of_le_of_ne (le_of_not_gt h) hD

def actualSurfaceColumnWaypoint (u : P) : P :=
  (if 0 ≤ u 1 then (1 : ℝ) else -1) • e 1

theorem actual_surface_column_waypoint_axes (u : P) :
    actualSurfaceColumnWaypoint u 0 = 0 ∧
    actualSurfaceColumnWaypoint u 1 = (if 0 ≤ u 1 then 1 else -1) := by
  constructor
  · change (if 0 ≤ u 1 then (1 : ℝ) else -1) * e 1 0 = 0
    rw [actual_surface_basis_at_coordinate,if_neg (by decide : (0 : Fin 2) ≠ 1),mul_zero]
  · change (if 0 ≤ u 1 then (1 : ℝ) else -1) * e 1 1 = _
    rw [actual_surface_basis_at_coordinate,if_pos rfl,mul_one]

theorem actual_surface_waypoint_first_leg_nonzero (u : P) (hu : u ≠ 0) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) :
    u + t • (actualSurfaceColumnWaypoint u-u) ≠ 0 := by
  by_cases hz : t = 0
  · simpa only [hz,zero_smul,add_zero] using hu
  have hp : 0<t := lt_of_le_of_ne ht (Ne.symm hz)
  intro he
  have h := congrFun he (1 : Fin 2)
  change u 1 + t * (actualSurfaceColumnWaypoint u 1-u 1) = 0 at h
  rw [(actual_surface_column_waypoint_axes u).2] at h
  by_cases hs : 0 ≤ u 1
  · rw [if_pos hs] at h
    have hh := mul_nonneg (sub_nonneg.mpr ht') hs
    nlinarith only [h,hh,hp]
  · rw [if_neg hs] at h
    have hh := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht') (le_of_not_ge hs)
    nlinarith only [h,hh,hp]

theorem actual_surface_waypoint_second_leg_nonzero (u : P) {t : ℝ} (ht : 0<t) :
    actualSurfaceColumnWaypoint u + t • (e 0-actualSurfaceColumnWaypoint u) ≠ 0 := by
  intro he
  have h := congrFun he (0 : Fin 2)
  change actualSurfaceColumnWaypoint u 0 + t * (e 0 0-actualSurfaceColumnWaypoint u 0) = 0 at h
  rw [(actual_surface_column_waypoint_axes u).1,actual_surface_basis_at_coordinate,
    if_pos rfl,sub_zero,mul_one,zero_add] at h
  exact ht.ne' h

#print axioms actual_surface_two_columns_continuous
#print axioms actual_surface_two_columns_exact_det
#print axioms actual_surface_two_columns_recover
#print axioms actual_surface_signed_det_scalar_positive
#print axioms actual_surface_waypoint_first_leg_nonzero
#print axioms actual_surface_waypoint_second_leg_nonzero
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
