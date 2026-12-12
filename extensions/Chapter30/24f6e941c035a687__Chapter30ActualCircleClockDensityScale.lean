import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Lebesgue.Map

/-! The volume scale from an actual circle marking is absorbed
by the same measured scale of the real moment coordinate. The
proof covers orientation-reversing markings, without pretending
the derivative of the marking is one. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

theorem actual_density_map_composed {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (f : X→Y) (hf : Measurable f)
    (w : Y→ℝ≥0∞) (hw : Measurable w) :
    Measure.map f (μ.withDensity (w∘f))=(Measure.map f μ).withDensity w := by
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply hf hs,withDensity_apply _ (hf hs),withDensity_apply _ hs,
    ←lintegral_indicator (hf hs),←lintegral_indicator hs,
    lintegral_map (hw.indicator hs) hf]
  apply lintegral_congr
  intro x
  by_cases h : f x∈s <;> simp [h]

/-- Literal affine clock normalization with no positive sign
assumption on the measured nonzero generator scale. -/
theorem actual_circle_clock_density_rescale (k : ℝ) (hk : k≠0)
    (w : ℝ→ℝ≥0∞) (hw : Measurable w) :
    Measure.map (fun x : ℝ => k*x)
      ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal |k| * w (k*x))) =
      (volume : Measure ℝ).withDensity w := by
  let f : ℝ→ℝ := fun x => k*x
  let c : ℝ≥0∞ := ENNReal.ofReal |k|
  let μ : Measure ℝ := c • volume
  have hf : Measurable f := measurable_const_mul k
  have hWhere : Measure.map f μ=volume := by
    rw [show μ=c • volume from rfl,Measure.map_smul]
    exact Real.smul_map_volume_mul_left hk
  have he : μ.withDensity (w∘f) = (volume : Measure ℝ).withDensity
      (fun x => c * w (f x)) := by
    rw [show μ=c • volume from rfl,withDensity_smul_measure,←withDensity_smul c (hw.comp hf)]
    rfl
  change Measure.map f ((volume : Measure ℝ).withDensity (fun x => c*w (f x)))=_
  rw [←he,actual_density_map_composed μ f hf w hw,hWhere]

/-- In the old clock read the unmarked coefficient; in the new
clock the same coefficient is evaluated at the inverse scaling. -/
theorem actual_circle_clock_density_old_argument (k : ℝ) (hk : k≠0)
    (w : ℝ→ℝ≥0∞) (hw : Measurable w) :
    Measure.map (fun x : ℝ => k*x)
      ((volume : Measure ℝ).withDensity (fun x => ENNReal.ofReal |k| * w x)) =
      (volume : Measure ℝ).withDensity (fun y => w (y/k)) := by
  have h := actual_circle_clock_density_rescale k hk (fun y => w (y/k))
    (hw.comp (measurable_id.div_const k))
  simpa only [mul_comm k, mul_div_cancel_right₀ _ hk] using h

#print axioms actual_density_map_composed
#print axioms actual_circle_clock_density_rescale
#print axioms actual_circle_clock_density_old_argument
end CannasHarness.Smooth.Ch30BookCircle
