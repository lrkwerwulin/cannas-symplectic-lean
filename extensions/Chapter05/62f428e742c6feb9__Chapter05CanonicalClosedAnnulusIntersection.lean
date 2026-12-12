import CannasHarness.Chapter05ActualAnnulusIntersection

/-! The actual standard finite area on the closed annulus. Unlike an open
interval embedding, its radial measure includes the endpoints as a subtype;
positivity of every relative open set is derived from dense interior. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ENNReal
namespace CannasHarness.Ch05CanonicalClosedAnnulusIntersection
open Ch05AnnulusGraphTopology Ch05ActualAnnulusIntersection

abbrev ClosedRadius := Icc (-1 : ℝ) 1

def radialArea : Measure ClosedRadius := (volume : Measure ℝ).comap Subtype.val

def closedAnnulusArea : Measure ClosedAnnulus :=
  (volume : Measure (AddCircle (1 : ℝ))).prod radialArea

private theorem radial_embedding : MeasurableEmbedding (Subtype.val : ClosedRadius → ℝ) :=
  isClosed_Icc.isClosedEmbedding_subtypeVal.measurableEmbedding

theorem radialArea_mass : radialArea univ = 2 := by
  rw [radialArea, radial_embedding.comap_apply]
  have him : (Subtype.val : ClosedRadius → ℝ) '' univ = Icc (-1 : ℝ) 1 := by
    ext r; simp
  rw [him, Real.volume_Icc]
  norm_num

theorem radialArea_finite : IsFiniteMeasure radialArea :=
  ⟨by rw [radialArea_mass]; norm_num⟩

theorem radialArea_openPos : radialArea.IsOpenPosMeasure := by
  constructor
  intro U hU hne
  rcases isOpen_induced_iff.mp hU with ⟨V, hV, hUV⟩
  obtain ⟨p, hp⟩ := hne
  have hpV : (p : ℝ) ∈ V := by rw [← hUV] at hp; exact hp
  have hpcl : (p : ℝ) ∈ closure (Ioo (-1 : ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (-1 : ℝ) ≠ 1)]
    exact p.property
  obtain ⟨r, hrV, hri⟩ := mem_closure_iff.mp hpcl V hV hpV
  have hpos : 0 < (volume : Measure ℝ) (V ∩ Ioo (-1 : ℝ) 1) :=
    (hV.inter isOpen_Ioo).measure_pos volume ⟨r, hrV, hri⟩
  have hsub : V ∩ Ioo (-1 : ℝ) 1 ⊆ (Subtype.val : ClosedRadius → ℝ) '' U := by
    intro s hs
    refine ⟨⟨s, hs.2.1.le, hs.2.2.le⟩, ?_, rfl⟩
    rw [← hUV]
    exact hs.1
  rw [radialArea, radial_embedding.comap_apply]
  exact ne_of_gt (hpos.trans_le (measure_mono hsub))

/-- Literal standard area 2 of the book's closed annulus. -/
theorem closedAnnulusArea_mass : closedAnnulusArea univ = 2 := by
  letI := radialArea_finite
  rw [closedAnnulusArea, ← univ_prod_univ, Measure.prod_prod, AddCircle.measure_univ,
    radialArea_mass]
  norm_num

theorem closedAnnulusArea_finite : IsFiniteMeasure closedAnnulusArea :=
  ⟨by rw [closedAnnulusArea_mass]; norm_num⟩

theorem closedAnnulusArea_openPos : closedAnnulusArea.IsOpenPosMeasure := by
  letI := radialArea_finite
  letI := radialArea_openPos
  change ((volume : Measure (AddCircle (1 : ℝ))).prod radialArea).IsOpenPosMeasure
  infer_instance

/-- No abstract finite-area or full-support supplier remains in this actual
standard-area graph intersection theorem. It still is not fixed-point existence. -/
theorem standard_area_graph_intersection
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus)
    (he : MeasurePreserving e closedAnnulusArea closedAnnulusArea)
    (hbottom : ∀ p, ((e p).2 : ℝ) = -1 ↔ (p.2 : ℝ) = -1)
    (htop : ∀ p, ((e p).2 : ℝ) = 1 ↔ (p.2 : ℝ) = 1)
    (f : AddCircle (1 : ℝ) → ℝ) (hf : Continuous f)
    (hb : ∀ c, f c ∈ Ioo (-1) 1) :
    ∃ c d, e (graphPoint f hb c) = graphPoint f hb d := by
  letI := closedAnnulusArea_finite
  letI := closedAnnulusArea_openPos
  exact closed_annulus_continuous_graph_intersection closedAnnulusArea e he hbottom htop f hf hb

#print axioms radialArea_mass
#print axioms radialArea_openPos
#print axioms closedAnnulusArea_mass
#print axioms closedAnnulusArea_openPos
#print axioms standard_area_graph_intersection
end CannasHarness.Ch05CanonicalClosedAnnulusIntersection
