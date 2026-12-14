import CannasHarness.Chapter11HoferActualSeparatedMarksContactDensity
import Mathlib.Tactic.FinCases

/-! Literal real angular density checks, including the three distinct
original standard source positions 1,i,-1. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000

noncomputable section
open CannasHarness.Smooth.Ch11HoferActualSeparatedMarks

def hoferEq76TrueMarks : Fin 3 → ℂ := ![1,Complex.I,-1]

theorem auditHoferEq76TrueMarksOnCircle (i : Fin 3) : hoferEq76TrueMarks i ∈ actualHoferSourceCircle := by
  fin_cases i
  · change ‖(1 : ℂ)‖=1
    norm_num
  · change ‖Complex.I‖=1
    exact Complex.norm_I
  · change ‖(-1 : ℂ)‖=1
    norm_num

theorem auditHoferEq76TrueMarksUnitSeparation ⦃i j : Fin 3⦄ (h : i ≠ j) :
    (1 : ℝ) ≤ ‖hoferEq76TrueMarks i - hoferEq76TrueMarks j‖ := by
  apply (sq_le_sq₀ (zero_le_one' ℝ) (norm_nonneg _)).1
  rw [Complex.sq_norm,Complex.normSq_apply]
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [hoferEq76TrueMarks,Complex.sub_re,Complex.sub_im,← Fin.val_eq_val]

theorem auditHoferEq76ActualSeparatedMarksForceUniformGauge
    {M : Type*} [PseudoMetricSpace M] {ρ r δ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) {u η : ℂ}
    (hu : u ∈ actualHoferSourceCircle) (hη : η ∈ actualHoferSourceCircle)
    (f : ℂ → M)
    (hmod : ∀ v ∈ actualHoferSourceCircle, ∀ w ∈ actualHoferSourceCircle,
      ‖v-w‖ < r → dist (f v) (f w) < δ)
    (hsep : ∀ ⦃i j : Fin 3⦄, i ≠ j → δ ≤
      dist (f (actualHoferBoundaryFraction ρ u η (hoferEq76TrueMarks i)))
        (f (actualHoferBoundaryFraction ρ u η (hoferEq76TrueMarks j)))) :
    min (1/4) (r/16) ≤ 1-ρ := by
  have h := actual_hofer_separated_target_marks_force_mobius_compact_margin h0 h1 zero_lt_one hu hη
    hoferEq76TrueMarks auditHoferEq76TrueMarksOnCircle auditHoferEq76TrueMarksUnitSeparation f hmod hsep
  simpa only [actualHoferGaugeMargin,one_mul] using h

theorem auditHoferEq76TruePointwiseActionDensity
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ρ r δ G A : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ < 1) (hr : 0 < r) {u η : ℂ}
    (hu : u ∈ actualHoferSourceCircle) (hη : η ∈ actualHoferSourceCircle)
    (f : ℂ → E) (Df : ℂ → ℂ →L[ℝ] E) (α : E → E →L[ℝ] ℝ)
    (hmod : ∀ v ∈ actualHoferSourceCircle, ∀ w ∈ actualHoferSourceCircle,
      ‖v-w‖ < r → dist (f v) (f w) < δ)
    (hsep : ∀ ⦃i j : Fin 3⦄, i ≠ j → δ ≤
      dist (f (actualHoferBoundaryFraction ρ u η (hoferEq76TrueMarks i)))
        (f (actualHoferBoundaryFraction ρ u η (hoferEq76TrueMarks j))))
    (hD : ∀ z ∈ actualHoferSourceCircle, HasFDerivAt f (Df z) z)
    (hG : ∀ z ∈ actualHoferSourceCircle, ‖Df z‖ ≤ G)
    (hA : ∀ z ∈ actualHoferSourceCircle, ‖α (f z)‖ ≤ A) (t : ℝ) :
    |α (f (actualHoferReparametrizedBoundaryPoint ρ u η t))
      (deriv (f ∘ actualHoferReparametrizedBoundaryPoint ρ u η) t)| ≤
      2*A*G / min (1/4) (r/16) := by
  have h := actual_hofer_true_contact_density_uniform_after_normalizing h0 h1 zero_lt_one hr hu hη
    hoferEq76TrueMarks auditHoferEq76TrueMarksOnCircle auditHoferEq76TrueMarksUnitSeparation
    f Df α hmod hsep hD hG hA t
  simpa only [actualHoferReparametrizedContactDensity,actualHoferGaugeMargin,one_mul] using h

#print axioms auditHoferEq76TrueMarksOnCircle
#print axioms auditHoferEq76TrueMarksUnitSeparation
#print axioms auditHoferEq76ActualSeparatedMarksForceUniformGauge
#print axioms auditHoferEq76TruePointwiseActionDensity
