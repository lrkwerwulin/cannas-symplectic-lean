import CannasHarness.Chapter25ActualHopfNoContinuousSection

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNoContinuousSection.Raw
open Chapter25ActualHopfRoundProjection Chapter25ActualHopfEquatorialTransition

/-- No continuous right inverse of the literal original Hopf map. -/
theorem literal_hopf_no_continuous_global_section :
    ¬ ∃ σ : HopfS2 → HopfS3, Continuous σ ∧ ∀ x, actualHopfRound (σ x) = x :=
  original_hopf_no_continuous_section

theorem literal_section_forces_periodic_equatorial_lift
    (σ : HopfS2 → HopfS3) (hc : Continuous σ) (hσ : ∀ x, actualHopfRound (σ x) = x) :
    ∃ F : ℝ → ℝ, Continuous F ∧ Function.Periodic F (2*Real.pi) ∧
      ∀ t, Complex.exp ((F t : ℂ)*Complex.I) = (transition (equatorialOverlap t)).val :=
  original_hopf_section_gives_periodic_lift σ hc hσ

#print axioms literal_hopf_no_continuous_global_section
#print axioms literal_section_forces_periodic_equatorial_lift
end CannasHarness.Chapter25ActualHopfNoContinuousSection.Raw
