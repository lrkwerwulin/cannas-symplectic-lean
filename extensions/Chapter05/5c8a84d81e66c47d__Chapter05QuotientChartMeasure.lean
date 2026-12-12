import CannasHarness.Chapter05CanonicalAnnulusArea
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Set Filter Topology MeasureTheory MeasureTheory.Measure
open scoped ENNReal
namespace CannasHarness.Smooth.Ch05QuotientChartMeasure
open Ch05CanonicalAnnulusArea Ch05NativeArclengthCharts
open Ch05PhaseProductHomeomorph Ch05NativeQuotientAnnulus

/-- Genuine half-open fundamental-domain representative of the native
annulus, used ONLY for measuring its original open quotient charts. -/
def fundamentalRepresentative (c : ℝ) (z : QuotientAnnulus) : ℝ × ℝ :=
  ((AddCircle.equivIoc (1 : ℝ) c z.1).val, z.2.val)

theorem fundamentalRepresentative_measurePreserving (c : ℝ) :
    MeasurePreserving (fundamentalRepresentative c) annulusArea
      ((volume : Measure (ℝ × ℝ)).restrict (Ioc c (c + 1) ×ˢ Ioo (-1 : ℝ) 1)) := by
  letI := tangentialArea_finite
  let μc : Measure (Ioc c (c + 1)) := (volume : Measure ℝ).comap Subtype.val
  have hc : μc univ = 1 := by
    change (volume : Measure ℝ).comap (Subtype.val : Ioc c (c + 1) → ℝ) univ = 1
    rw [comap_subtype_coe_apply measurableSet_Ioc]
    have hi : (Subtype.val : Ioc c (c + 1) → ℝ) '' univ = Ioc c (c + 1) := by ext x; simp
    rw [hi, Real.volume_Ioc]
    simp
  letI : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : Ioc c (c + 1) → ℝ)) :=
    ⟨by change μc univ < ∞; rw [hc]; norm_num⟩
  letI : IsFiniteMeasure ((volume : Measure ℝ).comap (Subtype.val : TangentialInterval → ℝ)) := tangentialArea_finite
  have hE := (AddCircle.measurePreserving_equivIoc (1 : ℝ) (a := c)).prod
    (MeasurePreserving.id tangentialArea)
  have hj := (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
    (s := Ioc c (c + 1)) measurableSet_Ioc).prod
    (measurePreserving_subtype_coe (μa := (volume : Measure ℝ))
      (s := Ioo (-1 : ℝ) 1) measurableSet_Ioo)
  have hcomp := hj.comp hE
  change MeasurePreserving
    (Prod.map (Subtype.val : Ioc c (c + 1) → ℝ) (Subtype.val : TangentialInterval → ℝ) ∘
      Prod.map (AddCircle.equivIoc (1 : ℝ) c) id)
    ((volume : Measure (AddCircle (1 : ℝ))).prod tangentialArea)
    (((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict (Ioc c (c + 1) ×ˢ Ioo (-1 : ℝ) 1))
  rw [← Measure.prod_restrict]
  exact hcomp

/-- On a native open arclength chart the measurable fundamental-domain
representative is the actual inverse, not a supplied coordinate map. -/
theorem fundamentalRepresentative_chart (c : ℝ) (x : ℝ × ℝ)
    (hx : x ∈ (arclengthChart c).source) :
    fundamentalRepresentative c (arclengthChart c x) = x := by
  rw [arclengthChart_source] at hx
  rw [arclengthChart_apply c x hx.2]
  simp only [fundamentalRepresentative, AddCircle.equivIoc_coe_eq (Ioo_subset_Ioc_self hx.1)]

/-- The original annulus area in every true quotient chart is exactly
Lebesgue area. No Jacobian or chart-measure identification is assumed. -/
theorem arclengthChart_measure_image (c : ℝ) (s : Set (ℝ × ℝ))
    (hs : MeasurableSet s) (hsub : s ⊆ (arclengthChart c).source) :
    annulusArea (arclengthChart c '' s) = volume s := by
  have hinj : Function.Injective (fundamentalRepresentative c) := by
    intro x y h
    apply Prod.ext
    · apply (AddCircle.equivIoc (1 : ℝ) c).injective
      apply Subtype.ext
      exact congrArg Prod.fst h
    · exact Subtype.ext (congrArg Prod.snd h)
  have heq : fundamentalRepresentative c ⁻¹' s = arclengthChart c '' s := by
    ext z
    constructor
    · intro hz
      refine ⟨fundamentalRepresentative c z, hz, ?_⟩
      apply hinj
      exact fundamentalRepresentative_chart c _ (hsub hz)
    · rintro ⟨x, hx, rfl⟩
      simpa only [mem_preimage, fundamentalRepresentative_chart c x (hsub hx)] using hx
  have hm := (fundamentalRepresentative_measurePreserving c).measure_preimage hs.nullMeasurableSet
  rw [heq, Measure.restrict_apply hs] at hm
  have hrect : s ∩ (Ioc c (c + 1) ×ˢ Ioo (-1 : ℝ) 1) = s := by
    apply inter_eq_left.mpr
    intro x hx
    have h := hsub hx
    rw [arclengthChart_source] at h
    exact ⟨Ioo_subset_Ioc_self h.1, h.2⟩
  simpa only [hrect] using hm

/-- Measurability of images through an actual open partial homeomorphism,
with the necessary SOURCE restriction explicit. -/
theorem partial_image_measurable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [BorelSpace X] [BorelSpace Y]
    (e : OpenPartialHomeomorph X Y) (s : Set X) (hs : MeasurableSet s) (hsub : s ⊆ e.source) :
    MeasurableSet (e '' s) := by
  have he := e.isOpenEmbedding_restrict.measurableEmbedding
  have ht : MeasurableSet ((Subtype.val : e.source → X) ⁻¹' s) := hs.preimage measurable_subtype_coe
  have hi : e.source.restrict e '' ((Subtype.val : e.source → X) ⁻¹' s) = e '' s := by
    ext y
    constructor
    · rintro ⟨x, hx, hxy⟩
      exact ⟨x.val, hx, hxy⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x, hsub hx⟩, hx, hxy⟩
  rw [← hi]
  exact he.measurableSet_image.mpr ht

#print axioms fundamentalRepresentative_measurePreserving
#print axioms fundamentalRepresentative_chart
#print axioms arclengthChart_measure_image
#print axioms partial_image_measurable
end CannasHarness.Smooth.Ch05QuotientChartMeasure
