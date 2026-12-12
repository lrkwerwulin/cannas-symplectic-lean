import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-! The literal unit angular marginal of the actual local circle
coordinates. This is a Lebesgue product identity; it does not
assume that a manifold Liouville measure already has these
coefficients in an additional chart. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace CannasHarness.Smooth.Ch30BookCircle

abbrev actualBookOpenTurnMeasure : Measure ℝ := volume.restrict (Ioo 0 1)

theorem actual_book_open_turn_mass :
    actualBookOpenTurnMeasure univ=1 := by
  simp [actualBookOpenTurnMeasure,Real.volume_Ioo]

/-- The precise Lebesgue Tonelli identity, in the
(base,angle,clock) order used by the verified native chart. -/
theorem actual_book_open_turn_tonelli {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    (w : E×ℝ→ℝ≥0∞) (hw : Measurable w) :
    Measure.map (Prod.snd : (E×ℝ)×ℝ→ℝ)
      (((μ.prod actualBookOpenTurnMeasure).prod ν).withDensity
        (fun p => w (p.1.1,p.2))) =
      ν.withDensity (fun t => ∫⁻ x, w (x,t) ∂μ) := by
  let τ := actualBookOpenTurnMeasure
  let big : Measure ((E×ℝ)×ℝ) := (μ.prod τ).prod ν
  let clock : (E×ℝ)×ℝ→ℝ := Prod.snd
  let W : (E×ℝ)×ℝ→ℝ≥0∞ := fun p => w (p.1.1,p.2)
  let m : ℝ→ℝ≥0∞ := fun t => ∫⁻ x, w (x,t) ∂μ
  have hc : Measurable clock := measurable_snd
  have hW : Measurable W :=
    hw.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  change Measure.map clock (big.withDensity W)=ν.withDensity m
  refine Measure.ext fun s hs => ?_
  have hs' : MeasurableSet (clock ⁻¹' s) := hc hs
  rw [Measure.map_apply hc hs,withDensity_apply W hs',withDensity_apply m hs,
    ←lintegral_indicator hs',←lintegral_indicator hs]
  change (∫⁻ p, (clock ⁻¹' s).indicator W p ∂(μ.prod τ).prod ν)=_
  rw [lintegral_prod_symm' _ (hW.indicator hs')]
  apply lintegral_congr
  intro t
  by_cases ht : t∈s
  · have hcut : (fun q : E×ℝ => (clock ⁻¹' s).indicator W (q,t)) =
        fun q => w (q.1,t) := by
      funext q
      exact indicator_of_mem (show (q,t)∈clock ⁻¹' s from ht) _
    rw [hcut,indicator_of_mem ht]
    have hwt : Measurable (fun q : E×ℝ => w (q.1,t)) :=
      hw.comp (measurable_fst.prodMk measurable_const)
    rw [lintegral_prod _ hwt.aemeasurable]
    change (∫⁻ x, ∫⁻ _ : ℝ, w (x,t) ∂τ ∂μ)=∫⁻ x, w (x,t) ∂μ
    apply lintegral_congr
    intro x
    rw [lintegral_const,show τ univ=1 from actual_book_open_turn_mass,mul_one]
  · have hcut : (fun q : E×ℝ => (clock ⁻¹' s).indicator W (q,t)) = 0 := by
      funext q
      exact indicator_of_notMem (show (q,t)∉clock ⁻¹' s from ht) _
    rw [hcut,indicator_of_notMem ht]
    change (∫⁻ _ : E×ℝ, 0 ∂μ.prod τ)=0
    rw [lintegral_zero]

/-- In such a product coordinate chart, one fixed angular
section is null for *every* nonnegative density, not merely the
angle-independent density. The geometric atlas bridge is a
separate theorem. -/
theorem actual_circle_angle_section_null {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] (τ ν : Measure ℝ) [SFinite τ] [SFinite ν]
    (a : ℝ) (ha : τ {a}=0) (w : (E×ℝ)×ℝ→ℝ≥0∞) :
    (((μ.prod τ).prod ν).withDensity w)
      {p : (E×ℝ)×ℝ | p.1.2=a}=0 := by
  let S : Set ((E×ℝ)×ℝ) := (univ ×ˢ ({a}:Set ℝ)) ×ˢ univ
  have hS : {p : (E×ℝ)×ℝ | p.1.2=a}=S := by
    ext p
    simp [S]
  have hμ : (μ.prod τ).prod ν S=0 := by
    rw [show S=(univ ×ˢ ({a}:Set ℝ)) ×ˢ univ from rfl,
      Measure.prod_prod,Measure.prod_prod,ha,mul_zero,zero_mul]
  exact hS.symm ▸ (withDensity_absolutelyContinuous ((μ.prod τ).prod ν) w) hμ

theorem actual_book_angle_seam_null {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] (ν : Measure ℝ) [SFinite ν]
    (a : ℝ) (w : (E×ℝ)×ℝ→ℝ≥0∞) :
    (((μ.prod actualBookOpenTurnMeasure).prod ν).withDensity w)
      {p : (E×ℝ)×ℝ | p.1.2=a}=0 :=
  actual_circle_angle_section_null μ actualBookOpenTurnMeasure ν a
    (measure_mono_null (inter_subset_left : ({a}:Set ℝ) ∩ Ioo 0 1 ⊆ {a}) (measure_singleton a)
      |> fun h => (Measure.restrict_apply (measurableSet_singleton a)).trans h) w

#print axioms actual_book_open_turn_mass
#print axioms actual_book_open_turn_tonelli
#print axioms actual_circle_angle_section_null
#print axioms actual_book_angle_seam_null
end CannasHarness.Smooth.Ch30BookCircle
