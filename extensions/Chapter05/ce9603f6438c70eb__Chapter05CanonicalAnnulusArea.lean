import CannasHarness.Chapter05ActualLocalAreaMeasure
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.OpenPos
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace CannasHarness.Smooth.Ch05CanonicalAnnulusArea
open Ch05PhaseProductHomeomorph Ch05NativeQuotientAnnulus

/-- Genuine Lebesgue length on the ORIGINAL open tangential interval,
not a supplied finite or probability measure. -/
def tangentialArea : Measure TangentialInterval :=
  (volume : Measure ℝ).comap Subtype.val

/-- Genuine uniform arclength Haar measure (period1) times actual
Lebesgue tangential length on the original native open annulus. -/
def annulusArea : Measure QuotientAnnulus :=
  (volume : Measure (AddCircle (1 : ℝ))).prod tangentialArea

theorem tangentialArea_mass_two : tangentialArea univ = 2 := by
  have he : MeasurableEmbedding (Subtype.val : TangentialInterval → ℝ) :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.measurableEmbedding
  rw [tangentialArea, he.comap_apply]
  have him : (Subtype.val : TangentialInterval → ℝ) '' univ = Ioo (-1 : ℝ) 1 := by ext x; simp
  rw [him, Real.volume_Ioo]
  norm_num

theorem tangentialArea_finite : IsFiniteMeasure tangentialArea :=
  ⟨by rw [tangentialArea_mass_two]; norm_num⟩

/-- Literal finite total area of the original R/Z times (-1,1): TWO. -/
theorem annulusArea_mass_two : annulusArea univ = 2 := by
  letI := tangentialArea_finite
  rw [annulusArea, ← univ_prod_univ, Measure.prod_prod, AddCircle.measure_univ, tangentialArea_mass_two]
  norm_num

theorem annulusArea_finite : IsFiniteMeasure annulusArea :=
  ⟨by rw [annulusArea_mass_two]; norm_num⟩

/-- The actual standard annulus area is positive on EVERY nonempty
native open set. This is proved from the genuine open interval
embedding and actual Haar product, not an abstract measure hypothesis. -/
theorem annulusArea_openPos : annulusArea.IsOpenPosMeasure := by
  letI : tangentialArea.IsOpenPosMeasure :=
    IsOpenPosMeasure.comap (volume : Measure ℝ) isOpen_Ioo.isOpenEmbedding_subtypeVal
  letI := tangentialArea_finite
  change ((volume : Measure (AddCircle (1 : ℝ))).prod tangentialArea).IsOpenPosMeasure
  infer_instance

#print axioms tangentialArea_mass_two
#print axioms tangentialArea_finite
#print axioms annulusArea_mass_two
#print axioms annulusArea_finite
#print axioms annulusArea_openPos
end CannasHarness.Smooth.Ch05CanonicalAnnulusArea
