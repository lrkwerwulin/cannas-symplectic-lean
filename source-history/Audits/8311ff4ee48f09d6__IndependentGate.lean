import CannasHarness.Chapter05CanonicalAnnulusArea
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ContDiff ENNReal
namespace CannasBilliardMeasureRaw
open CannasHarness.Smooth
open Ch05ActualChordGenerating Ch05NativeArclengthCharts Ch05AllValidChartReturn
open Ch05ActualLocalAreaMeasure Ch05CanonicalAnnulusArea Ch05OriginalChiAnnulus Ch05OriginalChiCircle
open Ch05NativeQuotientAnnulus
variable (K : Set ℂ) (hK : IsCompact K) (hs : StrictConvex ℝ K)
variable (χ : ℝ → ℂ) (hχ : ContDiff ℝ ∞ χ) (hb : range χ = frontier K)
variable (hu : ∀ a, ‖deriv χ a‖ = 1) (hp : Function.Periodic χ 1) (hId : BookOneTurnIdentification χ)
local notation "E" => actualPartialReturn K hK hs χ hχ hb hu hp hId
local notation "A" => chiAnnulusReturnHomeomorph K hK hs χ hχ hb hu hp hId

theorem raw_any_valid_original_chart_smooth (ci co : ℝ) (x : ℝ × ℝ)
    (hx : x ∈ (arclengthChart ci).source) (ht : A (arclengthChart ci x) ∈ (arclengthChart co).target) :
    ContDiffAt ℝ ∞ (actualLocalReturn K hK hs χ hχ hb hu hp hId ci co) x :=
  actual_return_smooth_any_valid_charts K hK hs χ hχ hb hu hp hId ci co x hx ht

theorem raw_actual_native_det_one (ci co : ℝ) (x : ℝ × ℝ) (hx : x ∈ (E ci co).source) :
    (fderiv ℝ (E ci co) x).det = 1 :=
  actual_partial_return_det_one K hK hs χ hχ hb hu hp hId ci co x hx

-- Concrete local Lebesgue measure statement, no Jacobian, injectivity,
-- derivative, smooth-map, or MeasurePreserving hypothesis is input.
theorem raw_actual_local_measurable_image (ci co : ℝ) (s : Set (ℝ × ℝ))
    (hsm : MeasurableSet s) (hsub : s ⊆ (E ci co).source) :
    volume ((E ci co) '' s) = volume s :=
  actual_chart_return_volume_image K hK hs χ hχ hb hu hp hId ci co s hsm hsub

theorem raw_actual_whole_chart_domain_volume (ci co : ℝ) :
    volume (E ci co).target = volume (E ci co).source := by
  have hm := actual_chart_return_volume_image K hK hs χ hχ hb hu hp hId ci co
    (E ci co).source (E ci co).open_source.measurableSet (fun _ h => h)
  have he : (E ci co) '' (E ci co).source = (E ci co).target :=
    PartialEquiv.image_source_eq_target (E ci co).toPartialEquiv
  rwa [he] at hm

theorem raw_actual_local_null_image (ci co : ℝ) (s : Set (ℝ × ℝ))
    (hsm : MeasurableSet s) (hsub : s ⊆ (E ci co).source) (hn : volume s = 0) :
    volume ((E ci co) '' s) = 0 :=
  (actual_chart_return_volume_image K hK hs χ hχ hb hu hp hId ci co s hsm hsub).trans hn

-- Actual standard native original annulus measure, NOT supplied abstract μ.
theorem raw_canonical_annulus_total_area_two : annulusArea univ = 2 := annulusArea_mass_two

theorem raw_canonical_annulus_finite_and_open_positive :
    IsFiniteMeasure annulusArea ∧ annulusArea.IsOpenPosMeasure :=
  ⟨annulusArea_finite, annulusArea_openPos⟩

theorem raw_canonical_every_neighbourhood_positive (p : QuotientAnnulus) (U : Set QuotientAnnulus)
    (hU : U ∈ 𝓝 p) : annulusArea U ≠ 0 := by
  letI := annulusArea_openPos
  intro hzero
  obtain ⟨V, hVU, hV, hpV⟩ := mem_nhds_iff.mp hU
  exact (hV.measure_ne_zero annulusArea ⟨p, hpV⟩) (measure_mono_null hVU hzero)

#print axioms raw_any_valid_original_chart_smooth
#print axioms raw_actual_native_det_one
#print axioms raw_actual_local_measurable_image
#print axioms raw_actual_whole_chart_domain_volume
#print axioms raw_actual_local_null_image
#print axioms raw_canonical_annulus_total_area_two
#print axioms raw_canonical_annulus_finite_and_open_positive
#print axioms raw_canonical_every_neighbourhood_positive
end CannasBilliardMeasureRaw
