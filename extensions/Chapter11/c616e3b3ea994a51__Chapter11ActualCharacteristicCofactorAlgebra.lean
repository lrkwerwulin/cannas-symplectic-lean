import CannasHarness.Chapter11ActualCharacteristicResidualLinearAlgebra
import Mathlib.Analysis.Normed.Operator.Bilinear

/-! The actual plane adjugate is precisely how the vector corresponding
to a pulled-back covector transforms when each parameter plane uses its
own standard area. It is defined polynomially before requiring invertibility. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8200000

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualS3NativeTangent
open scoped ContDiff
local notation "P" => ActualSurfaceCoord
local notation "e" => actualSurfaceBasis
local notation "E" => (P →L[ℝ] P)

def actualSurfaceCofactor (A : E) : E :=
  let q (i : Fin 2) : ActualSurfaceCov := ContinuousLinearMap.proj i
  A (e 1) 1 • (q 0).smulRight (e 0) - A (e 1) 0 • (q 1).smulRight (e 0) -
    A (e 0) 1 • (q 0).smulRight (e 1) + A (e 0) 0 • (q 1).smulRight (e 1)

theorem actual_surface_cofactor_smooth : ContDiff ℝ ∞ actualSurfaceCofactor := by
  let q (i : Fin 2) : ActualSurfaceCov := ContinuousLinearMap.proj i
  have h (i j : Fin 2) : ContDiff ℝ ∞ (fun A : E => A (e i) j) :=
    (contDiff_apply ℝ ℝ j).comp (ContinuousLinearMap.apply ℝ P (e i)).contDiff
  exact (((h 1 1).smul contDiff_const).sub ((h 1 0).smul contDiff_const)).sub
    ((h 0 1).smul contDiff_const) |>.add ((h 0 0).smul contDiff_const)

theorem actual_surface_cofactor_coordinate_zero (A : E) (v : P) :
    actualSurfaceCofactor A v 0 = A (e 1) 1 * v 0 - A (e 1) 0 * v 1 := by
  change A (e 1) 1 * (v 0 * e 0 0) - A (e 1) 0 * (v 1 * e 0 0) -
    A (e 0) 1 * (v 0 * e 1 0) + A (e 0) 0 * (v 1 * e 1 0) = _
  rw [actual_surface_basis_at_coordinate (0 : Fin 2) 0,if_pos rfl,
    actual_surface_basis_at_coordinate (1 : Fin 2) 0,if_neg (by decide : (0 : Fin 2) ≠ 1)]
  ring

theorem actual_surface_cofactor_coordinate_one (A : E) (v : P) :
    actualSurfaceCofactor A v 1 = A (e 0) 0 * v 1 - A (e 0) 1 * v 0 := by
  change A (e 1) 1 * (v 0 * e 0 1) - A (e 1) 0 * (v 1 * e 0 1) -
    A (e 0) 1 * (v 0 * e 1 1) + A (e 0) 0 * (v 1 * e 1 1) = _
  rw [actual_surface_basis_at_coordinate (0 : Fin 2) 1,if_neg (by decide : (1 : Fin 2) ≠ 0),
    actual_surface_basis_at_coordinate (1 : Fin 2) 1,if_pos rfl]
  ring

theorem actual_surface_generator_of_pulled_back_covector (l : ActualSurfaceCov) (A : E) :
    actualSurfaceCharacteristicVector (l.comp A) =
      actualSurfaceCofactor A (actualSurfaceCharacteristicVector l) := by
  funext i
  fin_cases i
  · change l (A (e 1)) = actualSurfaceCofactor A (actualSurfaceCharacteristicVector l) 0
    rw [actual_surface_covector_reads_two_true_coefficients,actual_surface_cofactor_coordinate_zero]
    change l (e 0) * A (e 1) 0 + l (e 1) * A (e 1) 1 =
      A (e 1) 1 * l (e 1) - A (e 1) 0 * (-(l (e 0)))
    ring
  · change -(l (A (e 0))) = actualSurfaceCofactor A (actualSurfaceCharacteristicVector l) 1
    rw [actual_surface_covector_reads_two_true_coefficients,actual_surface_cofactor_coordinate_one]
    change -(l (e 0) * A (e 0) 0 + l (e 1) * A (e 0) 1) =
      A (e 0) 0 * (-(l (e 0))) - A (e 0) 1 * l (e 1)
    ring

theorem actual_surface_operator_apply_in_true_axes (A : E) (v : P) (i : Fin 2) :
    A v i = v 0 * A (e 0) i + v 1 * A (e 1) i := by
  have h := congrArg (fun z : P => A z i) (actual_surface_coordinate_expansion v)
  rw [map_add,map_smul,map_smul] at h
  exact h.symm

theorem actual_surface_true_operator_det_minor (A : E) :
    A.det = A (e 0) 0 * A (e 1) 1 - A (e 1) 0 * A (e 0) 1 := by
  have h := actual_surface_derivative_det_is_true_pivot_minor A (0 : Fin 2)
  change A.det = A (e 0) 0 * A (e (actualCharacteristicOtherCoord 0)) (actualCharacteristicOtherCoord 0) -
    A (e (actualCharacteristicOtherCoord 0)) 0 * A (e 0) (actualCharacteristicOtherCoord 0) at h
  rwa [show actualCharacteristicOtherCoord (0 : Fin 2) = 1 by decide] at h

theorem actual_surface_cofactor_det_eq_true_det (A : E) : (actualSurfaceCofactor A).det = A.det := by
  rw [actual_surface_true_operator_det_minor (actualSurfaceCofactor A),
    actual_surface_true_operator_det_minor A]
  simp only [actual_surface_cofactor_coordinate_zero,actual_surface_cofactor_coordinate_one,
    actual_surface_basis_at_coordinate, if_neg (by decide : (1 : Fin 2) ≠ 0),
    if_neg (by decide : (0 : Fin 2) ≠ 1)]
  norm_num
  ring

theorem actual_surface_operator_times_cofactor (A : E) (v : P) :
    A (actualSurfaceCofactor A v) = A.det • v := by
  funext i
  rw [actual_surface_operator_apply_in_true_axes A (actualSurfaceCofactor A v) i,
    actual_surface_cofactor_coordinate_zero,actual_surface_cofactor_coordinate_one,
    actual_surface_true_operator_det_minor]
  change _ = (A (e 0) 0 * A (e 1) 1 - A (e 1) 0 * A (e 0) 1) * v i
  fin_cases i
  · change (A (e 1) 1 * v 0 - A (e 1) 0 * v 1) * A (e 0) 0 +
      (A (e 0) 0 * v 1 - A (e 0) 1 * v 0) * A (e 1) 0 =
      (A (e 0) 0 * A (e 1) 1 - A (e 1) 0 * A (e 0) 1) * v 0
    ring
  · change (A (e 1) 1 * v 0 - A (e 1) 0 * v 1) * A (e 0) 1 +
      (A (e 0) 0 * v 1 - A (e 0) 1 * v 0) * A (e 1) 1 =
      (A (e 0) 0 * A (e 1) 1 - A (e 1) 0 * A (e 0) 1) * v 1
    ring

theorem actual_surface_cofactor_is_signed_inverse (A : E) (hA : A.det ≠ 0) :
    actualSurfaceCofactor A =
      A.det • (A.toContinuousLinearEquivOfDetNeZero hA).symm.toContinuousLinearMap := by
  apply ContinuousLinearMap.ext
  intro v
  let D := A.toContinuousLinearEquivOfDetNeZero hA
  apply D.injective
  change A (actualSurfaceCofactor A v) = A (A.det • D.symm v)
  rw [actual_surface_operator_times_cofactor,map_smul,
    show A (D.symm v) = D (D.symm v) from rfl,D.apply_symm_apply]

theorem actual_surface_cofactor_sandwich_det (A B : E) :
    ((actualSurfaceCofactor A).comp (B.comp A)).det = A.det^2 * B.det := by
  change LinearMap.det ((actualSurfaceCofactor A).toLinearMap.comp (B.toLinearMap.comp A.toLinearMap)) = _
  rw [LinearMap.det_comp,LinearMap.det_comp,
    show (actualSurfaceCofactor A).toLinearMap.det = (actualSurfaceCofactor A).det from rfl,
    actual_surface_cofactor_det_eq_true_det]
  change A.det * (B.det * A.det) = _
  ring

def actualSurfaceCofactorLinearTrace (T : E) : ℝ := T (e 0) 0 + T (e 1) 1

theorem actual_surface_cofactor_sandwich_trace (A B : E) :
    actualSurfaceCofactorLinearTrace ((actualSurfaceCofactor A).comp (B.comp A)) =
      A.det * actualSurfaceCofactorLinearTrace B := by
  simp only [actualSurfaceCofactorLinearTrace,ContinuousLinearMap.comp_apply,
    actual_surface_cofactor_coordinate_zero,actual_surface_cofactor_coordinate_one]
  rw [actual_surface_operator_apply_in_true_axes B (A (e 0)) 0,
    actual_surface_operator_apply_in_true_axes B (A (e 0)) 1,
    actual_surface_operator_apply_in_true_axes B (A (e 1)) 0,
    actual_surface_operator_apply_in_true_axes B (A (e 1)) 1,
    actual_surface_true_operator_det_minor]
  ring

#print axioms actual_surface_cofactor_smooth
#print axioms actual_surface_generator_of_pulled_back_covector
#print axioms actual_surface_cofactor_det_eq_true_det
#print axioms actual_surface_operator_times_cofactor
#print axioms actual_surface_cofactor_is_signed_inverse
#print axioms actual_surface_cofactor_sandwich_det
#print axioms actual_surface_cofactor_sandwich_trace
end CannasHarness.Smooth.Ch11ActualS3NativeTangent
