import CannasHarness.Chapter24ActualHW18NonzeroMomentumRegularFree

set_option autoImplicit false
set_option warningAsError true
open scoped Manifold ContDiff
open CannasHarness.Smooth.Ch24HW18
namespace CannasHarness.Smooth.Ch24HW18.OriginalRaw

theorem raw_original_regular_value (j : ℝ) (hj : j ≠ 0) :
    (∃ p : Phase, nativeAngularMomentum p = j) ∧
    ∀ (p : Phase), nativeAngularMomentum p = j →
      Function.Surjective (show Model × DualModel →L[ℝ] ℝ from
        mfderiv PhaseI 𝓘(ℝ,ℝ) nativeAngularMomentum p) :=
  ⟨nativeAngularMomentum_surjective j,fun p hp =>
    (homework18_5_actual_nonzero_regular_free_and_pole_fibres.1 j hj).2.1 ⟨p,hp⟩⟩

theorem raw_actual_level_action_free (j : ℝ) (hj : j ≠ 0) (g : Circle) (p : Phase)
    (hp : nativeAngularMomentum p = j) (hf : cotangentTurn g p = p) : g = 1 :=
  (homework18_5_actual_nonzero_regular_free_and_pole_fibres.1 j hj).2.2 ⟨p,hp⟩ g
    (Subtype.ext hf)

theorem raw_both_actual_pole_fibres (p : Phase) (hp : p.proj = northPole ∨ p.proj = southPole) :
    nativeAngularMomentum p = 0 ∧
    (∀ g : Circle, g ≠ 1 → (cotangentTurn g p = p ↔ (show DualModel from p.snd) = 0)) := by
  obtain ⟨h0,hf⟩ := homework18_5_actual_nonzero_regular_free_and_pole_fibres.2 p hp
  exact ⟨h0, fun g hg => by simpa only [hg,false_or] using hf g⟩

#print axioms raw_original_regular_value
#print axioms raw_actual_level_action_free
#print axioms raw_both_actual_pole_fibres
end CannasHarness.Smooth.Ch24HW18.OriginalRaw
