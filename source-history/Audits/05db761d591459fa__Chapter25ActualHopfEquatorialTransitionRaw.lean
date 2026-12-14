import CannasHarness.Chapter25ActualHopfEquatorialTransition

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfEquatorialTransition.Raw
open Chapter25ActualHopfRoundProjection Chapter25ActualHopfCapTrivializations

theorem literal_overlap_south_to_north (b : HopfOverlap) (u : UnitPhase) :
    (southernProductInNorth b u).val =
      ((actualCapTrivialization 1).symm (southBase b,u)).val ∧
    (actualCapTrivialization 0 (southernProductInNorth b u)).1 = northBase b ∧
    (actualCapTrivialization 0 (southernProductInNorth b u)).2.val =
      (baseComplex b.val / (‖baseComplex b.val‖ : ℂ))*u.val := by
  refine ⟨southernProductInNorth_original b u,(actual_south_to_north_product b u).1,?_⟩
  rw [(actual_south_to_north_product b u).2,actual_overlap_transition_phase]

theorem literal_equator_positive_phase_and_winding :
    (∀ t : ℝ, (transition (equatorialOverlap t)).val = Complex.exp ((t : ℂ)*Complex.I)) ∧
    ∀ F : ℝ → ℝ, Continuous F →
      (∀ t : ℝ, Complex.exp ((F t : ℂ)*Complex.I) = (transition (equatorialOverlap t)).val) →
      ∀ t : ℝ, F (t+2*Real.pi)-F t = 2*Real.pi :=
  ⟨actual_equatorial_transition,actual_equatorial_winding_one⟩

#print axioms literal_overlap_south_to_north
#print axioms literal_equator_positive_phase_and_winding
end CannasHarness.Chapter25ActualHopfEquatorialTransition.Raw
