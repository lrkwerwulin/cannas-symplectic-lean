import CannasHarness.Chapter24ActualFootballCrossPowers

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter24ActualFootballCrossPowersRaw
open Function
open Chapter24WeightedSupportCircle Chapter24WeightedContinuousNormalization Chapter24WeightedActualProjectivization
  Chapter24ActualFootballCrossPowers

theorem original_football_coprime_projective_comparison_raw
    (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (hkl : k.Coprime l) :
    ∃ F : ComplexProjectiveQuotient (![k,l] : Fin 2 → ℕ) →
        ComplexProjectiveQuotient (fun _ : Fin 2 => 1),
      Continuous F ∧ Bijective F ∧ ∀ z : NonzeroVector 2,
        ∃ b : NonzeroVector 2, b.val 0 = z.val 0 ^ l ∧
          b.val 1 = z.val 1 ^ k ∧
          F (complexQuotientMk (![k,l] : Fin 2 → ℕ) z) =
            complexQuotientMk (fun _ : Fin 2 => 1) b := by
  refine ⟨actualFootballCrossPowerMap k l,actualFootballCrossPowerMap_continuous k l,
    actualFootballCrossPowerMap_bijective k l (by omega) (by omega) hkl,?_⟩
  intro z
  exact ⟨footballPowerNonzero k l z,rfl,rfl,actualFootballCrossPowerMap_mk k l z⟩

/-- Rescale the genuine negative-level circle reduction by no change of
weights; only use the already verified bridge to its genuine C× quotient. -/
theorem original_football_actual_negative_level_comparison_raw
    (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l) (hkl : k.Coprime l)
    (ξ : ℝ) (hξ : ξ < 0) :
    ∃ F : CircleReducedQuotient (![k,l] : Fin 2 → ℕ) ξ →
        ComplexProjectiveQuotient (fun _ : Fin 2 => 1),
      Continuous F ∧ Bijective F ∧ ∀ z : WeightedLevel (![k,l] : Fin 2 → ℕ) ξ,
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
  refine ⟨actualFootballCrossPowerMap k l ∘ e.symm,
    (actualFootballCrossPowerMap_continuous k l).comp e.symm.continuous_toFun,
    (actualFootballCrossPowerMap_bijective k l (by omega) (by omega) hkl).comp e.symm.bijective,?_⟩
  intro z
  let a := levelInNonzero (bookWeights k l) ξ hξ z
  exact ⟨footballPowerNonzero k l a,rfl,rfl,rfl⟩

#print axioms original_football_coprime_projective_comparison_raw
#print axioms original_football_actual_negative_level_comparison_raw
end CannasHarness.Chapter24ActualFootballCrossPowersRaw
