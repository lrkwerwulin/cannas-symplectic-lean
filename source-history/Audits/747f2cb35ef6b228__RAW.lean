import CannasHarness.Chapter24WeightedContinuousNormalization

/-! The literal joint signed level and nonzero complex input carrier,
with the actual coordinate formula for the normalized vector. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace CannasHarness.Chapter24WeightedContinuousNormalizationRAW
open Chapter24WeightedSupportCircle Chapter24WeightedRadialNormalization
  Chapter24WeightedContinuousNormalization

theorem literal_weighted_radius_joint_topology
    (n : ℕ) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) :
    let X := {p : ℝ × (Fin n → ℂ) // p.1 < 0 ∧ p.2 ≠ 0}
    let r : X → ℝ := positiveRadius w hw
    let N : X → Fin n → ℂ := fun p i ↦ (↑(r p) : ℂ)^w i * p.val.2 i
    Continuous r ∧ Continuous N ∧ ∀ p : X,
      0 < r p ∧ -(1/2 : ℝ) * (∑ i : Fin n, (w i : ℝ) * ‖N p i‖^2) = p.val.1 :=
  ⟨actual_positiveRadius_joint_continuous w hw,actual_normalizedVector_joint_continuous w hw,
    positiveRadius_spec w hw⟩

theorem literal_weighted_circle_and_radial_normalization
    (n : ℕ) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i)
    (p : {p : ℝ × (Fin n → ℂ) // p.1 < 0 ∧ p.2 ≠ 0})
    (g : Multiplicative (AddCircle (2 * Real.pi))) (a : ℝ) (ha : 0 < a) :
    letI := weightedAction w
    positiveRadius w hw (circleInput w g p) = positiveRadius w hw p ∧
      normalizedVector w hw (circleInput w g p) = g • normalizedVector w hw p ∧
      normalizedVector w hw (dilationInput w a ha p) = normalizedVector w hw p :=
  ⟨actual_positiveRadius_circle_invariant w hw g p,actual_normalizedVector_circle_equivariant w hw g p,
    actual_normalizedVector_positive_dilation_invariant w hw a ha p⟩

#print axioms literal_weighted_radius_joint_topology
#print axioms literal_weighted_circle_and_radial_normalization
end CannasHarness.Chapter24WeightedContinuousNormalizationRAW
