import CannasHarness.Chapter24ActualFootballPowerOpen

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter24ActualFootballPowerOpenRaw
open Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24ActualFootballCrossPowers Chapter24ActualFootballPowerOpen

theorem original_football_actual_negative_level_homeomorph_raw
    (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (hkl : k.Coprime l)
    (ξ : ℝ) (hξ : ξ < 0) :
    ∃ F : CircleReducedQuotient (![k,l] : Fin 2 → ℕ) ξ ≃ₜ
        ComplexProjectiveQuotient (fun _ : Fin 2 => 1),
      ∀ z : WeightedLevel (![k,l] : Fin 2 → ℕ) ξ,
        ∃ b : NonzeroVector 2, b.val 0 = z.val 0 ^ l ∧
          b.val 1 = z.val 1 ^ k ∧
          F (circleQuotientMk (![k,l] : Fin 2 → ℕ) ξ z) =
            complexQuotientMk (fun _ : Fin 2 => 1) b := by
  have hw : ∀ i, 0 < bookWeights k l i := by
    intro i
    fin_cases i
    · exact (show 0 < k by omega)
    · exact (show 0 < l by omega)
  let e := weightedProjectivization_homeomorph_original_circle_reduction
    (bookWeights k l) hw ξ hξ
  let F := actualFootballCrossPowerHomeomorph k l (by omega) (by omega) hkl
  refine ⟨e.symm.trans F,?_⟩
  intro z
  let a := levelInNonzero (bookWeights k l) ξ hξ z
  exact ⟨footballPowerNonzero k l a,rfl,rfl,actualFootballCrossPowerHomeomorph_mk k l
    (by omega) (by omega) hkl a⟩

#print axioms original_football_actual_negative_level_homeomorph_raw
end CannasHarness.Chapter24ActualFootballPowerOpenRaw
