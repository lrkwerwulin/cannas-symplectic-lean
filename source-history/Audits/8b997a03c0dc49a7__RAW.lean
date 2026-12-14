import CannasHarness.Chapter24ActualTeardropNormalJet

set_option autoImplicit false
set_option warningAsError true
noncomputable section

namespace CannasHarness.Chapter24ActualTeardropNormalJetRaw
open Chapter24WeightedSupportCircle Chapter24WeightedActualProjectivization
  Chapter24EffectiveWeightedProjectivization Chapter24WeightedNegativeLevelSlice
  Chapter24ActualTeardropNormalJet

theorem original_negative_level_pivot_raw {n : ℕ}
    (w : Fin n → ℕ) (i : Fin n) (ξ : ℝ) (hi : 0 < w i) (hξ : ξ < 0) :
    (∀ v : openEllipsoid w i ξ,
      putPivot i (↑(pivotRadius w i ξ v.val) : ℂ) v.val = (fillPivot w i ξ hi v).val.val) ∧
    ∃ L : Remaining i →L[ℝ] (Fin n → ℂ),
      HasFDerivAt (fun v : Remaining i => putPivot i (↑(pivotRadius w i ξ v) : ℂ) v) L 0 ∧
      (∀ v, L v i = 0) ∧ (∀ v (j : {j : Fin n // j ≠ i}), L v j.val = v j) := by
  refine ⟨fun _ => rfl, weightedNormalTangent i,
    actualWeightedFillAmbient_hasFDerivAt_normal w i ξ hi hξ, ?_, ?_⟩
  · intro v
    rw [weightedNormalTangent_apply, putPivot_here]
  · intro v j
    rw [weightedNormalTangent_apply, putPivot_other i j.val j.property]

theorem original_teardrop_root_of_unity_on_native_normal_raw
    (k : ℕ) (hk : 2 ≤ k)
    (g : RealResidual (![k,1] : Fin 2 → ℕ) (0 : Fin 2)) :
    ∃ m : ℕ, m < k ∧ ∀ v : Remaining (0 : Fin 2),
      fderiv ℝ (transverseRotate (![k,1] : Fin 2 → ℕ) (0 : Fin 2) (g : RadianGroup)) 0 v
          ⟨1, by decide⟩ =
        Complex.exp (Complex.I * (((m : ℝ)/(k : ℝ)*(2*Real.pi) : ℝ) : ℂ)) * v ⟨1, by decide⟩ :=
  actualTeardropExceptionalNormalJet k hk g

#print axioms original_negative_level_pivot_raw
#print axioms original_teardrop_root_of_unity_on_native_normal_raw
end CannasHarness.Chapter24ActualTeardropNormalJetRaw
