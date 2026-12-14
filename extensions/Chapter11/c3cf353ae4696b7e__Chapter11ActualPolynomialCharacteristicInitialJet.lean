import CannasHarness.Chapter11ActualPolynomialOvertwistedDisk
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The real first jet of the actual characteristic vector of the
polynomial example. The true singularity has an invertible oriented
jet and a nonreal conjugate pair with positive real part, not a
dynamical center. This is independent of its outer closed leaf. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
open Ch11ActualS3NativeTangent
open scoped ContDiff

theorem actual_twist_characteristic_has_literal_rotating_radial_components (u : ActualSurfaceCoord) :
    actualTwistDiskCharacteristic u =
      ![(1 - twistDiskRadiusSq u) * u 0 + (1 - 2 * twistDiskRadiusSq u) * (2 * u 1),
        (1 - twistDiskRadiusSq u) * u 1 - (1 - 2 * twistDiskRadiusSq u) * (2 * u 0)] := by
  funext j
  fin_cases j
  · change actualTwistDiskCovector u (actualSurfaceBasis 1) = _
    rw [actual_twist_disk_covector_literal_on_true_tangents]
    norm_num [actualSurfaceBasis,Pi.basisFun_apply,Pi.single_apply,← Fin.val_eq_val]
    ring
  · change -actualTwistDiskCovector u (actualSurfaceBasis 0) = _
    rw [actual_twist_disk_covector_literal_on_true_tangents]
    norm_num [actualSurfaceBasis,Pi.basisFun_apply,Pi.single_apply,← Fin.val_eq_val]
    ring

def twistCharacteristicLinearJet : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord :=
  ContinuousLinearMap.pi ![twistSurfaceProjection 0 + (2 : ℝ) • twistSurfaceProjection 1,
    (-2 : ℝ) • twistSurfaceProjection 0 + twistSurfaceProjection 1]

def twistCharacteristicLinearCorrection : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord :=
  ContinuousLinearMap.pi ![-twistSurfaceProjection 0 - (4 : ℝ) • twistSurfaceProjection 1,
    (4 : ℝ) • twistSurfaceProjection 0 - twistSurfaceProjection 1]

theorem actual_twist_characteristic_exact_first_jet_plus_radial_correction (u : ActualSurfaceCoord) :
    actualTwistDiskCharacteristic u =
      twistCharacteristicLinearJet u + twistDiskRadiusSq u • twistCharacteristicLinearCorrection u := by
  rw [actual_twist_characteristic_has_literal_rotating_radial_components]
  funext j
  fin_cases j
  · change (1 - twistDiskRadiusSq u) * u 0 + (1 - 2 * twistDiskRadiusSq u) * (2 * u 1) =
      (u 0 + 2 * u 1) + twistDiskRadiusSq u * (-u 0 - 4 * u 1)
    ring
  · change (1 - twistDiskRadiusSq u) * u 1 - (1 - 2 * twistDiskRadiusSq u) * (2 * u 0) =
      (-2 * u 0 + u 1) + twistDiskRadiusSq u * (4 * u 0 - u 1)
    ring

theorem actual_twist_characteristic_initial_has_true_fderiv :
    HasFDerivAt actualTwistDiskCharacteristic twistCharacteristicLinearJet 0 := by
  have h0 : twistDiskRadiusSq (0 : ActualSurfaceCoord) = 0 := by simp [twistDiskRadiusSq]
  have hR : HasFDerivAt twistDiskRadiusSq (0 : ActualSurfaceCov) 0 :=
    (actual_twist_disk_radius_has_true_fderiv 0).congr_fderiv (by simp [twistDiskRadiusDerivative])
  have hN : HasFDerivAt twistCharacteristicLinearCorrection twistCharacteristicLinearCorrection 0 :=
    twistCharacteristicLinearCorrection.hasFDerivAt
  have hQ := hR.smul hN
  have hZ : HasFDerivAt (fun u => twistDiskRadiusSq u • twistCharacteristicLinearCorrection u)
      (0 : ActualSurfaceCoord →L[ℝ] ActualSurfaceCoord) 0 := by
    refine hQ.congr_fderiv ?_
    simp [h0]
  have hL : HasFDerivAt twistCharacteristicLinearJet twistCharacteristicLinearJet 0 :=
    twistCharacteristicLinearJet.hasFDerivAt
  have hF := hL.add hZ
  rw [add_zero] at hF
  exact hF.congr_of_eventuallyEq (Filter.Eventually.of_forall
    actual_twist_characteristic_exact_first_jet_plus_radial_correction)

def actualTwistCharacteristicInitialMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => fderiv ℝ actualTwistDiskCharacteristic 0 (actualSurfaceBasis j) i

theorem actual_twist_characteristic_initial_matrix_is_literal :
    actualTwistCharacteristicInitialMatrix = !![1,2; -2,1] := by
  ext i j
  change fderiv ℝ actualTwistDiskCharacteristic 0 (actualSurfaceBasis j) i = _
  rw [actual_twist_characteristic_initial_has_true_fderiv.fderiv]
  fin_cases i <;> fin_cases j <;>
    norm_num [twistCharacteristicLinearJet,twistSurfaceProjection,actualSurfaceBasis,
      Pi.basisFun_apply,Pi.single_apply,← Fin.val_eq_val]

theorem actual_twist_characteristic_initial_elliptic_focus_invariants :
    Matrix.det actualTwistCharacteristicInitialMatrix = 5 ∧
    Matrix.trace actualTwistCharacteristicInitialMatrix = 2 ∧
    (Matrix.trace actualTwistCharacteristicInitialMatrix)^2 -
      4 * Matrix.det actualTwistCharacteristicInitialMatrix = -16 := by
  rw [actual_twist_characteristic_initial_matrix_is_literal]
  norm_num [Matrix.det_fin_two,Matrix.trace_fin_two]

#print axioms actual_twist_characteristic_has_literal_rotating_radial_components
#print axioms actual_twist_characteristic_exact_first_jet_plus_radial_correction
#print axioms actual_twist_characteristic_initial_has_true_fderiv
#print axioms actual_twist_characteristic_initial_matrix_is_literal
#print axioms actual_twist_characteristic_initial_elliptic_focus_invariants

end CannasHarness.Smooth.Ch11ActualPolynomialOvertwist
