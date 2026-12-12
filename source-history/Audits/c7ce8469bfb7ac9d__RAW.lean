import CannasHarness.Chapter25ActualHW19WeightedTorusMoment

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff BigOperators CannasHarness.Smooth.Ch25HW19Weights
open CannasHarness.Smooth CannasHarness.Smooth.Ch25HW19Weights
namespace CannasHW19WeightedTorusOriginalGate

theorem actual_book_weighted_torus_hamiltonian (n : ℕ) (k : Fin n → ℤ) (c : Fin n → ℝ) :
    let A := actualWeightedTorusAction k
    let W := actualComplexStandardSymplectic (Fin n)
    let μ := actualWeightedTorusMoment k c
    (∀ (t : Fin n → Circle) (z : Fin n → ℂ) (i : Fin n),
      A.action t z i = ((t i ^ k i : Circle) : ℂ) * z i) ∧
    (∀ p u v : Fin n → ℂ, Form.eval₂ W.form p u v =
      ∑ i : Fin n, ((u i).re * (v i).im - (v i).re * (u i).im)) ∧
    A.IsHamiltonian W ∧ IsMomentMap A W μ :=
  ⟨fun _ _ _ => rfl, actualComplexStandardSymplectic_eval,
    actualWeightedTorusAction_isHamiltonian k c,actualWeightedTorusMoment_isMomentMap k c⟩

theorem actual_book_radian_angle_covector_formula (n : ℕ) (k : Fin n → ℤ)
    (c v : Fin n → ℝ) (z : Fin n → ℂ) :
    actualWeightedTorusMoment k c z (actualNativeRadianTangent v) =
      ∑ i : Fin n, (-(k i : ℝ) * ‖z i‖ ^ 2 / 2 + c i) * v i := by
  simp only [actualWeightedTorusMoment_apply,actualBookRadianCoords_radianTangent,
    actualWeightedMomentCoordinate,Complex.normSq_eq_norm_sq]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem actual_book_radian_tangent_of_literal_circle_exponentials (n : ℕ) (v : Fin n → ℝ) :
    HasMFDerivAt 𝓘(ℝ,ℝ)
      𝓘(ℝ,CannasHarness.Chapter29StandardCircleProductManifold.CircleProductModel (Fin n))
      (fun t : ℝ => fun i => Circle.exp (t * v i)) 0
      (ContinuousLinearMap.toSpanSingleton ℝ (actualNativeRadianTangent v)) :=
  actualNativeRadianTangent_initialDerivative v

theorem actual_book_radian_velocity_no_period_factor (n : ℕ) (k : Fin n → ℤ)
    (v : Fin n → ℝ) (z : Fin n → ℂ) :
    (actualWeightedTorusAction k).fundamental (actualNativeRadianTangent v) z =
      fun i => (((k i : ℝ) * v i : ℝ) : ℂ) * Complex.I * z i := by
  rw [actualWeightedTorusFundamental,actualBookRadianCoords_radianTangent]

theorem actual_book_zero_coordinate_weight_does_not_require_effectiveness
    (n : ℕ) (k : Fin n → ℤ) (c : Fin n → ℝ) (i : Fin n) (h : k i = 0)
    (t : Fin n → Circle) (z : Fin n → ℂ) :
    (actualWeightedTorusAction k).action t z i = z i ∧
      actualWeightedMomentCoordinate k c z i = c i := by
  change ((t i ^ k i : Circle) : ℂ) * z i = z i ∧
    actualWeightedMomentCoordinate k c z i = c i
  simp [actualWeightedMomentCoordinate,h]

#print axioms actual_book_weighted_torus_hamiltonian
#print axioms actual_book_radian_angle_covector_formula
#print axioms actual_book_radian_tangent_of_literal_circle_exponentials
#print axioms actual_book_radian_velocity_no_period_factor
#print axioms actual_book_zero_coordinate_weight_does_not_require_effectiveness
end CannasHW19WeightedTorusOriginalGate
