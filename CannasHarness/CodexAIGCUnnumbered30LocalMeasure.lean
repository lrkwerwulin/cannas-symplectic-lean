import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Constructions.Pi

/-! Cannas §30 local period-one normalization. The map is the ordinary
Lebesgue pushforward for the actual squared-radius coordinates on ℂⁿ.
This is not yet a Liouville-volume measure or a global toric atlas theorem. -/
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open scoped BigOperators ENNReal
namespace CannasHarness.Delzant

/-- The moment coordinate corresponding to a period-one circle parameter. -/
def ch30PeriodOneRadius (z : ℂ) : ℝ := Real.pi * ‖z‖ ^ 2

theorem ch30PeriodOneRadius_continuous : Continuous ch30PeriodOneRadius :=
  continuous_const.mul (continuous_norm.pow 2)

theorem ch30PeriodOneRadius_nonneg (z : ℂ) : 0 ≤ ch30PeriodOneRadius z := by
  unfold ch30PeriodOneRadius
  positivity

/-- The normalized one-coordinate disk law includes the empty sublevels
and the zero-radius boundary. -/
theorem ch30PeriodOneRadius_map_Iic (b : ℝ) :
    (Measure.map ch30PeriodOneRadius (volume : Measure ℂ)) (Iic b) = ENNReal.ofReal b := by
  rw [Measure.map_apply ch30PeriodOneRadius_continuous.measurable measurableSet_Iic]
  by_cases hb : 0 ≤ b
  · have hb' := div_nonneg hb Real.pi_pos.le
    have he : ch30PeriodOneRadius ⁻¹' Iic b =
        Metric.closedBall 0 (Real.sqrt (b / Real.pi)) := by
      ext z
      change (Real.pi * ‖z‖ ^ 2 ≤ b) ↔ _
      rw [Metric.mem_closedBall, dist_zero_right, Real.le_sqrt (norm_nonneg _) hb']
      simpa [mul_comm Real.pi] using
        (le_div_iff₀ Real.pi_pos (a := ‖z‖ ^ 2) (b := b)).symm
    rw [he, Complex.volume_closedBall, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      Real.sq_sqrt hb']
    have hpi : (NNReal.pi : ℝ≥0∞) = ENNReal.ofReal Real.pi := by
      rw [← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal]
    rw [hpi, ← ENNReal.ofReal_mul hb', div_mul_cancel₀ _ Real.pi_ne_zero]
  · have he : ch30PeriodOneRadius ⁻¹' Iic b = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro z hz
      exact hb ((ch30PeriodOneRadius_nonneg z).trans hz)
    rw [he, measure_empty, ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hb)]

/-- The complete one-coordinate Lebesgue pushforward, not just disk volume. -/
theorem ch30PeriodOneRadius_map_volume :
    Measure.map ch30PeriodOneRadius (volume : Measure ℂ) =
      (volume : Measure ℝ).restrict (Ici 0) := by
  let μ := Measure.map ch30PeriodOneRadius (volume : Measure ℂ)
  let ν := (volume : Measure ℝ).restrict (Ici 0)
  have he (b : ℝ) : μ (Iic b) = ν (Iic b) := by
    rw [ch30PeriodOneRadius_map_Iic]
    change ENNReal.ofReal b = (volume.restrict (Ici 0)) (Iic b)
    rw [Measure.restrict_apply measurableSet_Iic]
    have hs : Iic b ∩ Ici (0 : ℝ) = Icc 0 b := by ext x; simp [and_comm]
    rw [hs, Real.volume_Icc, sub_zero]
  refine Measure.ext_of_Ioc' μ ν ?_ ?_
  · intro a b hab
    have hm := measure_mono (Ioc_subset_Iic_self (a := a) (b := b)) (μ := μ)
    exact ((hm.trans_lt (by rw [ch30PeriodOneRadius_map_Iic]; exact ENNReal.ofReal_lt_top))).ne
  · intro a b hab
    have hm : μ (Iic a) ≠ ⊤ := by rw [ch30PeriodOneRadius_map_Iic]; exact ENNReal.ofReal_ne_top
    have hn : ν (Iic a) ≠ ⊤ := by rw [← he a]; exact hm
    rw [← Iic_sdiff_Iic, measure_sdiff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic hm,
      measure_sdiff (Iic_subset_Iic.2 hab.le) nullMeasurableSet_Iic hn, he b, he a]

/-- The usual ordinary product Lebesgue pushforward on the actual
nonnegative orthant, for any finite dimension. -/
theorem ch30PeriodOneRadius_product_map_volume (n : ℕ) :
    Measure.map (fun z : Fin n → ℂ => fun i => ch30PeriodOneRadius (z i))
      (volume : Measure (Fin n → ℂ)) =
      (volume : Measure (Fin n → ℝ)).restrict {s | ∀ i, 0 ≤ s i} := by
  letI : SigmaFinite (Measure.map ch30PeriodOneRadius (volume : Measure ℂ)) := by
    rw [ch30PeriodOneRadius_map_volume]
    infer_instance
  change Measure.map _ (Measure.pi (fun _ : Fin n => (volume : Measure ℂ))) =
    (Measure.pi (fun _ : Fin n => (volume : Measure ℝ))).restrict _
  rw [Measure.pi_map_pi (f := fun _ : Fin n => ch30PeriodOneRadius)
    (fun _ => ch30PeriodOneRadius_continuous.measurable.aemeasurable)]
  simp_rw [ch30PeriodOneRadius_map_volume]
  rw [← Measure.restrict_pi_pi]
  congr 1
  ext s
  simp only [Set.mem_univ_pi, mem_Ici, mem_setOf_eq]

/-- With the radian coordinate t=|z|²/2, the same normalized disk has
measure 2πt. Thus the period-one result above carries no hidden factor. -/
theorem ch30RadianRadius_map_Iic (b : ℝ) :
    (Measure.map (fun z : ℂ => ‖z‖ ^ 2 / 2) (volume : Measure ℂ)) (Iic b) =
      ENNReal.ofReal ((2 * Real.pi) * b) := by
  have hr : Measurable (fun z : ℂ => ‖z‖ ^ 2 / 2) :=
    ((continuous_norm.pow 2).div_const _).measurable
  rw [Measure.map_apply hr measurableSet_Iic, ← ch30PeriodOneRadius_map_Iic,
    Measure.map_apply ch30PeriodOneRadius_continuous.measurable measurableSet_Iic]
  congr 1
  ext z
  change ‖z‖ ^ 2 / 2 ≤ b ↔ Real.pi * ‖z‖ ^ 2 ≤ (2 * Real.pi) * b
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  rw [show (2 * Real.pi) * b = Real.pi * (b * 2) by ring]
  exact (mul_le_mul_iff_right₀ Real.pi_pos).symm

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch30PeriodOneRadius_map_Iic
#print axioms CannasHarness.Delzant.ch30PeriodOneRadius_map_volume
#print axioms CannasHarness.Delzant.ch30PeriodOneRadius_product_map_volume
#print axioms CannasHarness.Delzant.ch30RadianRadius_map_Iic
