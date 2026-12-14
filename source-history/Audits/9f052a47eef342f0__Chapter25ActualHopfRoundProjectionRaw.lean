import CannasHarness.Chapter25ActualHopfRoundProjection

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter25ActualHopfRoundProjection.Raw
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization

/-- The original diagonal action has exactly the fibers of the literal
Hopf projection of unit vectors in ℂ². -/
theorem original_hopf_fibers (z w : WeightedLevel unitWeights (-(1/2))) :
    letI := circleLevelAction unitWeights (-(1/2))
    actualHopfRound z = actualHopfRound w ↔ ∃ g : RadianGroup, g • w = z :=
  actualHopfRound_fibers z w

theorem original_hopf_literal_coordinates (z : WeightedLevel unitWeights (-(1/2))) :
    (actualHopfRound z).val 0 = (2 * (z.val 0 * star (z.val 1))).re ∧
    (actualHopfRound z).val 1 = (2 * (z.val 0 * star (z.val 1))).im ∧
    (actualHopfRound z).val 2 = Complex.normSq (z.val 0) - Complex.normSq (z.val 1) :=
  ⟨rfl,rfl,rfl⟩

theorem original_hopf_is_roundSphere_orbit_projection (z : HopfS3) :
    ∃ e : CircleReducedQuotient unitWeights (-(1/2)) ≃ₜ
      Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      e (circleQuotientMk unitWeights (-(1/2)) z) = actualHopfRound z :=
  ⟨actualHopfRoundQuotientHomeomorph,actualHopfRoundQuotientHomeomorph_mk z⟩

#print axioms original_hopf_fibers
#print axioms original_hopf_literal_coordinates
#print axioms original_hopf_is_roundSphere_orbit_projection
end CannasHarness.Chapter25ActualHopfRoundProjection.Raw
