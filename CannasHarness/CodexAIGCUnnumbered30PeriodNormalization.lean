import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Changing from period-one lattice coordinates to radians

This exact pushforward is conditional only on knowing the period-one measure.
It does not assume or prove the Duistermaat–Heckman theorem.
-/
set_option autoImplicit false
noncomputable section
namespace CannasHarness.Delzant
open Set MeasureTheory

def ch30RadianRescale {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ :=
  (2 * Real.pi)⁻¹ • x

/-- Radian coordinates divide the period-one moment by (2π).
The density rescales by ( (2π)^n), and the support is also rescaled. -/
theorem ch30Map_radianRescale_volume_restrict (n : ℕ) (S : Set (Fin n → ℝ)) :
    Measure.map ch30RadianRescale ((volume : Measure (Fin n → ℝ)).restrict S) =
      ENNReal.ofReal ((2 * Real.pi)^n) •
        (volume : Measure (Fin n → ℝ)).restrict (ch30RadianRescale '' S) := by
  have hp : 0 < 2 * Real.pi := by positivity
  let e : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) :=
    Homeomorph.smulOfNeZero ((2 * Real.pi)⁻¹) (inv_ne_zero hp.ne')
  have he : (⇑e : (Fin n → ℝ) → Fin n → ℝ) = ch30RadianRescale := rfl
  have h₀ : Measure.map ch30RadianRescale (volume : Measure (Fin n → ℝ)) =
      ENNReal.ofReal ((2 * Real.pi)^n) • volume := by
    unfold ch30RadianRescale
    rw [Measure.map_addHaar_smul _ (inv_ne_zero hp.ne')]
    simp only [Module.finrank_pi_fintype, Module.finrank_self, Finset.sum_const, nsmul_one,
      Finset.card_univ, Fintype.card_fin, inv_pow, inv_inv,
      abs_of_nonneg (pow_nonneg hp.le _)]
    norm_cast
  have hemb := e.toMeasurableEquiv.measurableEmbedding
  have heq : e ⁻¹' (e '' S) = S := preimage_image_eq _ e.injective
  rw [← he]
  have hh := hemb.restrict_map (volume : Measure (Fin n → ℝ)) (e '' S)
  change (Measure.map e volume).restrict (e '' S) = Measure.map e (volume.restrict (e ⁻¹' (e '' S))) at hh
  rw [heq] at hh
  rw [← hh, he, h₀, Measure.restrict_smul]

/-- Conversion of any already-verified period-one toric pushforward. -/
theorem ch30Convert_periodOne_to_radian {X : Type*} [MeasurableSpace X] {n : ℕ}
    (μ₁ : X → Fin n → ℝ) (m : Measure X) (S : Set (Fin n → ℝ))
    (hμ : Measurable μ₁)
    (hPeriodOne : Measure.map μ₁ m = (volume : Measure (Fin n → ℝ)).restrict S) :
    Measure.map (ch30RadianRescale ∘ μ₁) m =
      ENNReal.ofReal ((2 * Real.pi)^n) •
        (volume : Measure (Fin n → ℝ)).restrict (ch30RadianRescale '' S) := by
  have h : Measurable (ch30RadianRescale (n := n)) :=
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)).continuous.measurable
  rw [← Measure.map_map h hμ, hPeriodOne, ch30Map_radianRescale_volume_restrict]

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch30Map_radianRescale_volume_restrict
#print axioms CannasHarness.Delzant.ch30Convert_periodOne_to_radian
