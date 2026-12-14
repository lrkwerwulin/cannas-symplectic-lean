import CannasHarness.Chapter11ActualCharacteristicSignedColumnAlgebra
import Mathlib.Topology.UnitInterval

/-! An actual operator-norm continuous path with strictly signed determinant.
The second column first turns to the signed perpendicular; the first then
moves through a nonzero two-segment hinge to e₀. Three clamped affine clocks
give one globally continuous path without a piecewise continuity premise. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7600000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open unitInterval

local notation "P" => ActualSurfaceCoord
local notation "e" => actualSurfaceBasis
local notation "J" => actualSurfacePositiveQuarterTurn
local notation "sgn" => actualSurfaceSignedDetScalar

def actualSurfaceColumnClock (k : ℝ) (t : I) : ℝ :=
  min 1 (max 0 (3 * (t : ℝ)-k))

theorem actual_surface_clock_continuous (k : ℝ) : Continuous (actualSurfaceColumnClock k) :=
  continuous_const.min (continuous_const.max ((continuous_const.mul continuous_subtype_val).sub continuous_const))

theorem actual_surface_clock_bounds (k : ℝ) (t : I) :
    0 ≤ actualSurfaceColumnClock k t ∧ actualSurfaceColumnClock k t ≤ 1 := by
  exact ⟨le_min zero_le_one (le_max_left _ _),min_le_left _ _⟩

theorem actual_surface_clock_eq_zero {k : ℝ} (t : I) (h : 3*(t : ℝ) ≤ k) :
    actualSurfaceColumnClock k t = 0 := by
  rw [actualSurfaceColumnClock,max_eq_left (sub_nonpos.mpr h),min_eq_right zero_le_one]

theorem actual_surface_clock_eq_one {k : ℝ} (t : I) (h : k+1 ≤ 3*(t : ℝ)) :
    actualSurfaceColumnClock k t = 1 := by
  rw [actualSurfaceColumnClock,min_eq_left]
  exact le_trans (by linarith only [h] : 1 ≤ 3*(t : ℝ)-k) (le_max_right _ _)

def actualSurfaceHingedFirstColumn (u : P) (t : I) : P :=
  (u + actualSurfaceColumnClock 1 t • (actualSurfaceColumnWaypoint u-u)) +
    actualSurfaceColumnClock 2 t • (e 0-actualSurfaceColumnWaypoint u)

def actualSurfaceTurnedSecondColumn (u v : P) (sig : ℝ) (t : I) : P :=
  (1-actualSurfaceColumnClock 0 t) • v +
    actualSurfaceColumnClock 0 t • (sig • J (actualSurfaceHingedFirstColumn u t))

theorem actual_surface_hinged_column_continuous (u : P) :
    Continuous (actualSurfaceHingedFirstColumn u) :=
  (continuous_const.add ((actual_surface_clock_continuous 1).smul continuous_const)).add
    ((actual_surface_clock_continuous 2).smul continuous_const)

theorem actual_surface_turned_column_continuous (u v : P) (sig : ℝ) :
    Continuous (actualSurfaceTurnedSecondColumn u v sig) :=
  ((continuous_const.sub (actual_surface_clock_continuous 0)).smul continuous_const).add
    ((actual_surface_clock_continuous 0).smul (continuous_const.smul
      (actual_surface_positive_quarter_turn_continuous.comp (actual_surface_hinged_column_continuous u))))

theorem actual_surface_hinged_column_first_third (u : P) (t : I) (h : 3*(t : ℝ) ≤ 1) :
    actualSurfaceHingedFirstColumn u t = u := by
  rw [actualSurfaceHingedFirstColumn,actual_surface_clock_eq_zero t h,
    actual_surface_clock_eq_zero t (h.trans (by norm_num : (1 : ℝ) ≤ 2)),
    zero_smul,zero_smul,add_zero,add_zero]

theorem actual_surface_hinged_column_ne_zero (u : P) (hu : u ≠ 0) (t : I) :
    actualSurfaceHingedFirstColumn u t ≠ 0 := by
  by_cases ht : 3*(t : ℝ) ≤ 2
  · rw [actualSurfaceHingedFirstColumn,actual_surface_clock_eq_zero t ht,zero_smul,add_zero]
    exact actual_surface_waypoint_first_leg_nonzero u hu (actual_surface_clock_bounds 1 t).1
      (actual_surface_clock_bounds 1 t).2
  · have h2 : 2 < 3*(t : ℝ) := lt_of_not_ge ht
    have h₁ : actualSurfaceColumnClock 1 t = 1 :=
      actual_surface_clock_eq_one t (by linarith only [h2])
    have h₂ : 0 < actualSurfaceColumnClock 2 t := by
      apply lt_min zero_lt_one
      apply lt_of_lt_of_le (sub_pos.mpr h2)
      exact le_max_right _ _
    rw [actualSurfaceHingedFirstColumn,h₁,one_smul,add_sub_cancel]
    exact actual_surface_waypoint_second_leg_nonzero u h₂

def actualSurfaceSignedColumnPath (D : P →L[ℝ] P) : C(I, P →L[ℝ] P) :=
  let u := D (e 0)
  let v := D (e 1)
  ⟨fun t => actualSurfaceLinearColumns (actualSurfaceHingedFirstColumn u t)
    (actualSurfaceTurnedSecondColumn u v (sgn D) t),
    actual_surface_two_columns_continuous (actual_surface_hinged_column_continuous u)
      (actual_surface_turned_column_continuous u v (sgn D))⟩

theorem actual_surface_sqsum_pos {u : P} (hu : u ≠ 0) : 0 < u 0 ^ 2 + u 1 ^ 2 := by
  have hh : u 0 ≠ 0 ∨ u 1 ≠ 0 := by
    by_contra hn
    push Not at hn
    exact hu (funext (by intro j; fin_cases j; exacts [hn.1,hn.2]))
  rcases hh with h | h
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg _)
  · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero h)

theorem actual_surface_signed_column_path_exact_signed_det (D : P →L[ℝ] P) (t : I) :
    let u := actualSurfaceHingedFirstColumn (D (e 0)) t
    let a := actualSurfaceColumnClock 0 t
    sgn D * (actualSurfaceSignedColumnPath D t).det =
      (1-a) * (sgn D * D.det) + a * (u 0 ^ 2 + u 1 ^ 2) := by
  let u := actualSurfaceHingedFirstColumn (D (e 0)) t
  let a := actualSurfaceColumnClock 0 t
  let v := D (e 1)
  have hD := actual_surface_derivative_det_is_true_pivot_minor D (0 : Fin 2)
  change D.det = D (e 0) 0 * D (e (actualCharacteristicOtherCoord 0)) (actualCharacteristicOtherCoord 0) -
    D (e (actualCharacteristicOtherCoord 0)) 0 * D (e 0) (actualCharacteristicOtherCoord 0) at hD
  rw [show actualCharacteristicOtherCoord (0 : Fin 2) = 1 by decide] at hD
  have hSigma := actual_surface_signed_det_scalar_square D
  change sgn D * (actualSurfaceLinearColumns u
    ((1-a) • v + a • (sgn D • J u))).det =
      (1-a) * (sgn D * D.det) + a * (u 0 ^ 2 + u 1 ^ 2)
  rw [actual_surface_two_columns_exact_det]
  change sgn D * (u 0 * ((1-a)*v 1 + a*(sgn D*u 0)) -
    ((1-a)*v 0 + a*(sgn D*(-u 1)))*u 1) = _
  by_cases ht : 3*(t : ℝ) ≤ 1
  · have hu : u = D (e 0) := actual_surface_hinged_column_first_third _ t ht
    rw [hu,hD]
    change sgn D * (D (e 0) 0 * ((1-a)*v 1 + a*(sgn D*D (e 0) 0)) -
      ((1-a)*v 0 + a*(sgn D*(-D (e 0) 1)))*D (e 0) 1) =
      (1-a) * (sgn D * (D (e 0) 0 * v 1 - v 0 * D (e 0) 1)) +
        a * (D (e 0) 0 ^ 2 + D (e 0) 1 ^ 2)
    calc
      _ = (1-a) * (sgn D * (D (e 0) 0 * v 1 - v 0 * D (e 0) 1)) +
        a * (sgn D)^2 * (D (e 0) 0 ^ 2 + D (e 0) 1 ^ 2) := by ring
      _ = _ := by rw [hSigma,mul_one]
  · have ha : a = 1 := actual_surface_clock_eq_one t (by linarith only [lt_of_not_ge ht])
    rw [ha]
    calc
      _ = (sgn D)^2 * (u 0 ^ 2 + u 1 ^ 2) := by ring
      _ = _ := by rw [hSigma]; ring

theorem actual_surface_signed_column_path_strictly_signed (D : P →L[ℝ] P)
    (hD : D.det ≠ 0) (t : I) : 0 < sgn D * (actualSurfaceSignedColumnPath D t).det := by
  let a := actualSurfaceColumnClock 0 t
  let u := actualSurfaceHingedFirstColumn (D (e 0)) t
  have hD' := actual_surface_signed_det_scalar_positive D hD
  have hu₀ : D (e 0) ≠ 0 := by
    intro h
    have h' := actual_surface_two_columns_exact_det (D (e 0)) (D (e 1))
    rw [actual_surface_two_columns_recover,h] at h'
    exact hD (by simpa using h')
  have hu := actual_surface_sqsum_pos (actual_surface_hinged_column_ne_zero _ hu₀ t)
  rw [actual_surface_signed_column_path_exact_signed_det]
  change 0 < (1-a) * (sgn D * D.det) + a*(u 0 ^ 2 + u 1 ^ 2)
  by_cases h : a = 0
  · rwa [h,sub_zero,one_mul,zero_mul,add_zero]
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr (actual_surface_clock_bounds 0 t).2) hD'.le)
      (mul_pos (lt_of_le_of_ne (actual_surface_clock_bounds 0 t).1 (Ne.symm h)) hu)

theorem actual_surface_signed_column_path_det_ne_zero (D : P →L[ℝ] P)
    (hD : D.det ≠ 0) (t : I) : (actualSurfaceSignedColumnPath D t).det ≠ 0 := by
  intro h
  have hp := actual_surface_signed_column_path_strictly_signed D hD t
  rw [h,mul_zero] at hp
  exact (lt_irrefl _) hp

theorem actual_surface_signed_column_path_start (D : P →L[ℝ] P) :
    actualSurfaceSignedColumnPath D 0 = D := by
  change actualSurfaceLinearColumns (actualSurfaceHingedFirstColumn (D (e 0)) 0)
    (actualSurfaceTurnedSecondColumn (D (e 0)) (D (e 1)) (sgn D) 0) = D
  have hu : actualSurfaceHingedFirstColumn (D (e 0)) 0 = D (e 0) :=
    actual_surface_hinged_column_first_third _ 0 (by norm_num)
  have ha : actualSurfaceColumnClock 0 0 = 0 := actual_surface_clock_eq_zero 0 (by norm_num)
  rw [hu,actualSurfaceTurnedSecondColumn,ha,sub_zero,one_smul,zero_smul,add_zero,
    actual_surface_two_columns_recover]

theorem actual_surface_signed_column_path_end (D : P →L[ℝ] P) :
    actualSurfaceSignedColumnPath D 1 = actualSurfaceLinearColumns (e 0) (sgn D • e 1) := by
  have h₀ : actualSurfaceColumnClock 0 1 = 1 := actual_surface_clock_eq_one 1 (by norm_num)
  have h₁ : actualSurfaceColumnClock 1 1 = 1 := actual_surface_clock_eq_one 1 (by norm_num)
  have h₂ : actualSurfaceColumnClock 2 1 = 1 := actual_surface_clock_eq_one 1 (by norm_num)
  have hu : actualSurfaceHingedFirstColumn (D (e 0)) 1 = e 0 := by
    rw [actualSurfaceHingedFirstColumn,h₁,h₂,one_smul,one_smul,
      add_sub_cancel,add_sub_cancel]
  change actualSurfaceLinearColumns (actualSurfaceHingedFirstColumn (D (e 0)) 1)
    (actualSurfaceTurnedSecondColumn (D (e 0)) (D (e 1)) (sgn D) 1) = _
  rw [actualSurfaceTurnedSecondColumn,h₀,sub_self,zero_smul,one_smul,zero_add,hu,
    actual_surface_positive_quarter_turn_e0]

#print axioms actualSurfaceSignedColumnPath
#print axioms actual_surface_signed_column_path_exact_signed_det
#print axioms actual_surface_signed_column_path_strictly_signed
#print axioms actual_surface_signed_column_path_start
#print axioms actual_surface_signed_column_path_end
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
