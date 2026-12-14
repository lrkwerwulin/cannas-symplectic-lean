import CannasHarness.Chapter24WeightedActualProjectivization

/-! Literal nonzero complex vectors, weighted complex units and the
author's actual weighted radian circle on the signed level. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped Topology

namespace CannasHarness.Chapter24WeightedActualProjectivizationRAW
open Chapter24WeightedSupportCircle Chapter24WeightedContinuousNormalization
  Chapter24WeightedActualProjectivization

noncomputable def literal_weighted_projective_orbit_comparison
    (n : ℕ) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (ξ : ℝ) (hξ : ξ < 0) :
    (letI := complexNonzeroAction w;
      Quotient (MulAction.orbitRel ℂˣ {z : Fin n → ℂ // z ≠ 0})) ≃ₜ
    (letI := circleLevelAction w ξ;
      Quotient (MulAction.orbitRel (Multiplicative (AddCircle (2 * Real.pi)))
        {z : Fin n → ℂ // momentValue w z = ξ})) :=
  weightedProjectivization_homeomorph_original_circle_reduction w hw ξ hξ

theorem literal_projective_comparison_sends_actual_representative
    (n : ℕ) (w : Fin n → ℕ) (hw : ∀ i, 0 < w i) (ξ : ℝ) (hξ : ξ < 0)
    (z : {z : Fin n → ℂ // z ≠ 0}) :
    letI := complexNonzeroAction w
    letI := circleLevelAction w ξ
    let x := normalizeToLevel w hw ξ hξ z
    literal_weighted_projective_orbit_comparison n w hw ξ hξ
      (Quotient.mk (MulAction.orbitRel ℂˣ {v : Fin n → ℂ // v ≠ 0}) z) =
    Quotient.mk (MulAction.orbitRel (Multiplicative (AddCircle (2 * Real.pi)))
      {v : Fin n → ℂ // momentValue w v = ξ}) x :=
  weightedProjectivization_homeomorph_on_representative w hw ξ hξ z

#print axioms literal_weighted_projective_orbit_comparison
#print axioms literal_projective_comparison_sends_actual_representative
end CannasHarness.Chapter24WeightedActualProjectivizationRAW
