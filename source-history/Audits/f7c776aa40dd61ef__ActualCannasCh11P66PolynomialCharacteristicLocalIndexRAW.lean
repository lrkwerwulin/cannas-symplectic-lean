import CannasHarness.Chapter11ActualPolynomialCharacteristicLocalIndex

/-! Literal audit of the same true graph characteristic field.
The local turn is computed on actual centered circles inside the
disk, rather than from the already verified outer periodic leaf. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 950000

noncomputable section
open Set
open CannasHarness.Smooth
open Ch11ActualS3NativeTangent Ch11ActualPolynomialOvertwist

theorem auditActualPolynomialCharacteristicFirstJetAndIndex (r : ℝ) (hr : 0 < r) (hR : r < 1) :
    (fun i j : Fin 2 => fderiv ℝ actualTwistDiskCharacteristic (0 : ActualSurfaceCoord)
      (actualSurfaceBasis j) i) = (!![1,2; -2,1] : Matrix (Fin 2) (Fin 2) ℝ) ∧
    (∀ t : ℝ, actualTwistCenteredTestCircle r t ∈ interior actualTwistClosedDisk) ∧
    (∀ k : ℤ, ActualRelativeLinkHasAngleIndex (actualTwistCharacteristicLinkRelativeDirection r) k ↔ k = 1) :=
  ⟨actual_twist_characteristic_initial_matrix_is_literal,
    fun t => (actual_twist_characteristic_centered_small_circles_inside_and_crossed hr hR t).1,
    actual_twist_characteristic_link_has_angle_index_iff_one hr⟩

theorem auditActualPolynomialRelativeComplexUnitDirection
    (r : ℝ) (hr : 0 < r) (t : ℝ) :
    (actualTwistCharacteristicLinkValue r t / (‖actualTwistCharacteristicLinkValue r t‖ : ℂ)) /
      (actualTwistCharacteristicLinkValue r 0 / (‖actualTwistCharacteristicLinkValue r 0‖ : ℂ)) =
      Complex.exp (((2*Real.pi*t : ℝ) : ℂ) * Complex.I) :=
  actual_twist_characteristic_relative_unit_direction_is_one_turn hr t

#print axioms auditActualPolynomialCharacteristicFirstJetAndIndex
#print axioms auditActualPolynomialRelativeComplexUnitDirection
