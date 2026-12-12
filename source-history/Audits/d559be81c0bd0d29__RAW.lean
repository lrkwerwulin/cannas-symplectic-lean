import CannasHarness.Chapter25ActualHW19RectangularMoment

/-! Independent literal-scope checks of the original rectangular problem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 600000
set_option maxSynthPendingDepth 4
set_option backward.isDefEq.respectTransparency false
noncomputable section
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator BigOperators
open scoped CannasHarness.Smooth.Ch25HW19Unitary
open CannasHarness.Smooth CannasHarness.Smooth.Ch25HW19Unitary
open CannasHarness.Smooth.Ch25HW19Rectangular

section
variable {r c : Type} [Fintype r] [Fintype c] [DecidableEq r]
local notation "A" => Matrix r c ℂ
local notation "M" => Matrix r r ℂ
local notation "W" => Matrix.unitaryGroup r ℂ
local notation "K" => UnitaryModel r

theorem raw_HW19_5_actual_rectangular_left_gram :
    (∀ (g : W) (a : A), (actualRectangularUnitaryAction (ι := r) (κ := c)).action g a = (g:M)*a) ∧
    (∀ a u v : A, Form.eval₂ (rectStandardSymplectic r c).form a u v =
      ∑ j : c, ∑ i : r, ((u i j).re * (v i j).im - (v i j).re * (u i j).im)) ∧
    (actualRectangularUnitaryAction (ι := r) (κ := c)).IsSymplectic (rectStandardSymplectic r c) ∧
    ∃ μ : A → K,
      (∀ a : A, (μ a : M) = (-(Complex.I / 2)) • (a*aᴴ - 1)) ∧
      (∀ a : A, μ a = 0 ↔ a*aᴴ = (1:M)) ∧
      (∀ (a : A) (X : K), (traceDual (μ a)) X = (Matrix.trace ((μ a : M)ᴴ * (X:M))).re) ∧
      IsMomentMap (actualRectangularUnitaryAction (ι := r) (κ := c)) (rectStandardSymplectic r c)
        (fun a => traceDual (μ a)) := by
  exact ⟨actualRectangularUnitaryAction_value, rectStandardSymplectic_eval_coordinates,
    actualRectangularUnitaryAction_isSymplectic,correctedRectGram,correctedRectGram_exact,
    correctedRectGram_zero_level,fun _ _ => rfl,homework19_5_corrected_normalized_moment⟩

theorem raw_HW19_5_actual_left_generator (a : A) (X : K) :
    (actualRectangularUnitaryAction (ι := r) (κ := c)).fundamental X a = (X:M) * a :=
  actualRectangularUnitaryAction_fundamental X a
end

/-- No function with the exact matrix printed by the author, paired
using trace(A*B), meets the native moment equation even in 1×1. -/
theorem raw_HW19_5_literal_sign_refuted :
    let A := Matrix (Fin 1) (Fin 1) ℂ
    let K := UnitaryModel (Fin 1)
    ¬ ∃ μ : A → K,
      (∀ a : A, (μ a : A) = (Complex.I / 2) • (a*aᴴ) +
        ((1:ℂ) / (2*Complex.I)) • (1 : A)) ∧
      IsMomentMap (actualRectangularUnitaryAction (ι := Fin 1) (κ := Fin 1))
        (rectStandardSymplectic (Fin 1) (Fin 1)) (fun a => traceDual (μ a)) := by
  dsimp only
  rintro ⟨μ,hm,h⟩
  have he : μ = printedRectGram := by
    funext a
    exact Subtype.ext ((hm a).trans (printedRectGram_exact a).symm)
  rw [he] at h
  exact homework19_5_printed_sign_not_moment h

#print axioms raw_HW19_5_actual_rectangular_left_gram
#print axioms raw_HW19_5_actual_left_generator
#print axioms raw_HW19_5_literal_sign_refuted
