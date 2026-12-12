import CannasHarness.Chapter30ActualCircleAngleTonelli
import CannasHarness.Chapter30ActualCircleClockDensityScale
import Mathlib.Tactic.NormNum

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle.RawAudit

theorem raw_unit_angle_and_actual_clock_marginal {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] (T : Set ℝ) (w : E×ℝ→ℝ≥0∞) (hw : Measurable w) :
    ((volume : Measure ℝ).restrict (Ioo 0 1)) univ=1 ∧
    Measure.map (fun p : (E×ℝ)×ℝ => p.2)
      (((μ.prod ((volume : Measure ℝ).restrict (Ioo 0 1))).prod (volume.restrict T)).withDensity
         (fun p => w (p.1.1,p.2))) =
       (volume.restrict T).withDensity (fun t => ∫⁻ x, w (x,t) ∂μ) :=
  ⟨actual_book_open_turn_mass,actual_book_open_turn_tonelli μ _ w hw⟩

theorem raw_actual_borel_coordinate_section_null {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] (T : Set ℝ) (w : (E×ℝ)×ℝ→ℝ≥0∞) :
    (((μ.prod ((volume : Measure ℝ).restrict (Ioo 0 1))).prod (volume.restrict T)).withDensity w)
      {p : (E×ℝ)×ℝ | p.1.2=1/2}=0 :=
  actual_book_angle_seam_null μ _ _ w

theorem raw_reverse_marking_true_clock_normalization (w : ℝ→ℝ≥0∞) (hw : Measurable w) :
    Measure.map (fun x : ℝ => (-3)*x)
      ((volume : Measure ℝ).withDensity (fun x => 3 * w x)) =
      (volume : Measure ℝ).withDensity (fun y => w (y/(-3))) := by
  have h := actual_circle_clock_density_old_argument (-3) (by norm_num) w hw
  simpa only [abs_neg,abs_of_nonneg (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_ofNat] using h

#print axioms raw_unit_angle_and_actual_clock_marginal
#print axioms raw_actual_borel_coordinate_section_null
#print axioms raw_reverse_marking_true_clock_normalization
end CannasHarness.Smooth.Ch30BookCircle.RawAudit
