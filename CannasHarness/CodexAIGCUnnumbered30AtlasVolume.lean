import CannasHarness.CodexAIGCUnnumbered30AtlasMeasure
import CannasHarness.CodexAIGCUnnumbered30OverlapMeasure

/-! The exact overlap change of variables glues ordinary chart Lebesgue
measures on the actual Delzant quotient. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology Filter
namespace CannasHarness.Delzant

variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local notation "Q" => ch29KernelOrbitQuotient v bounds
local instance : MeasurableSpace (ch29KernelOrbitQuotient v bounds) := borel _
local instance : BorelSpace (ch29KernelOrbitQuotient v bounds) := ⟨rfl⟩

theorem ch30ChartLebesgue_eq_ambient_map (c : Ch29VertexChartData v bounds) :
    ch30ChartLebesgue c = Measure.map (ch29VertexPartialHomeomorph c).symm
      ((volume : Measure (Fin n → ℂ)).restrict (ch29VertexPartialHomeomorph c).target) := by
  let e := ch29VertexPartialHomeomorph c
  let μ : Measure (Fin n → ℂ) := volume
  let μ' := μ.comap (Subtype.val : e.target → Fin n → ℂ)
  have hmap : Measure.map (Subtype.val : e.target → Fin n → ℂ) μ' = μ.restrict e.target :=
    map_comap_subtype_coe e.open_target.measurableSet μ
  have hinv : AEMeasurable e.symm (Measure.map (Subtype.val : e.target → Fin n → ℂ) μ') := by
    rw [hmap]
    exact e.continuousOn_symm.aemeasurable e.open_target.measurableSet
  rw [← hmap, AEMeasurable.map_map_of_aemeasurable hinv measurable_subtype_coe.aemeasurable]
  rfl

private theorem ch30ChartLebesgue_restrict_trans_source (c c' : Ch29VertexChartData v bounds) :
    let e := ch29VertexPartialHomeomorph c
    let f := ch29VertexPartialHomeomorph c'
    let t := e.symm.trans f
    (ch30ChartLebesgue c).restrict (e.source ∩ f.source) =
      Measure.map e.symm ((volume : Measure (Fin n → ℂ)).restrict t.source) := by
  intro e f t
  have hem : MeasurableSet e.target := e.open_target.measurableSet
  have ha : AEMeasurable e.symm ((volume : Measure (Fin n → ℂ)).restrict e.target) :=
    e.continuousOn_symm.aemeasurable hem
  have hs : MeasurableSet (e.source ∩ f.source) :=
    e.open_source.measurableSet.inter f.open_source.measurableSet
  rw [ch30ChartLebesgue_eq_ambient_map, Measure.restrict_map_of_aemeasurable ha hs]
  have hpre : e.symm ⁻¹' (e.source ∩ f.source) ∩ e.target = t.source := by
    rw [show t.source = e.target ∩ e.symm ⁻¹' f.source from OpenPartialHomeomorph.trans_source _ _]
    ext w
    constructor
    · rintro ⟨⟨_,hf⟩,he⟩
      exact ⟨he,hf⟩
    · rintro ⟨he,hf⟩
      exact ⟨⟨e.map_target he,hf⟩,he⟩
  rw [Measure.restrict_restrict' hem]
  rw [hpre]

/-- The literal chart measures agree on chart overlap, via the exact
volume change of variables for the actual partial transition. -/
theorem ch30ChartLebesgue_overlap (c c' : Ch29VertexChartData v bounds) :
    let e := ch29VertexPartialHomeomorph c
    let f := ch29VertexPartialHomeomorph c'
    (ch30ChartLebesgue c).restrict (e.source ∩ f.source) =
      (ch30ChartLebesgue c').restrict (e.source ∩ f.source) := by
  intro e f
  let t := e.symm.trans f
  let μ : Measure (Fin n → ℂ) := volume
  have hcov : Measure.map t (μ.restrict t.source) = μ.restrict t.target :=
    ch30VertexPartialTransition_map_volume_restrict c c'
  have htr : AEMeasurable t (μ.restrict t.source) :=
    t.continuousOn.aemeasurable t.open_source.measurableSet
  have hfin : AEMeasurable f.symm (Measure.map t (μ.restrict t.source)) := by
    rw [hcov]
    exact (f.continuousOn_symm.mono (by
      rw [show t.target = f.target ∩ f.symm ⁻¹' e.source from OpenPartialHomeomorph.trans_target _ _]
      exact inter_subset_left)).aemeasurable t.open_target.measurableSet
  have htarget : (f.symm.trans e).source = t.target := rfl
  rw [ch30ChartLebesgue_restrict_trans_source c c',
    inter_comm e.source f.source, ch30ChartLebesgue_restrict_trans_source c' c, htarget,
    ← hcov, AEMeasurable.map_map_of_aemeasurable hfin htr]
  apply Measure.map_congr
  filter_upwards [ae_restrict_mem t.open_source.measurableSet] with w hw
  have hp : e.symm w ∈ f.source := by
    rw [show t.source = e.target ∩ e.symm ⁻¹' f.source from OpenPartialHomeomorph.trans_source _ _] at hw
    exact hw.2
  exact (f.left_inv hp).symm

/-- Existence and uniqueness are unconditional under the existing Delzant
and facet presentation conditions; overlap compatibility is now proved. -/
theorem ch30AtlasVolume_existsUnique
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    ∃! μ : Measure Q, ∀ c : Ch29VertexChartData v bounds,
      μ.restrict (ch29VertexPartialHomeomorph c).source = ch30ChartLebesgue c :=
  ch30AtlasLebesgue_existsUnique hD hF ch30ChartLebesgue_overlap

/-- The unique Borel measure obtained from literal chart Lebesgue. -/
def ch30AtlasVolume
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    Measure Q := (ch30AtlasVolume_existsUnique hD hF).exists.choose

theorem ch30AtlasVolume_restrict_source
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (c : Ch29VertexChartData v bounds) :
    (ch30AtlasVolume hD hF).restrict (ch29VertexPartialHomeomorph c).source =
      ch30ChartLebesgue c := (ch30AtlasVolume_existsUnique hD hF).exists.choose_spec c

theorem ch30AtlasVolume_restrict_source_eq_ambient_map
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (c : Ch29VertexChartData v bounds) :
    (ch30AtlasVolume hD hF).restrict (ch29VertexPartialHomeomorph c).source =
      Measure.map (ch29VertexPartialHomeomorph c).symm
        ((volume : Measure (Fin n → ℂ)).restrict (ch29VertexPartialHomeomorph c).target) :=
  (ch30AtlasVolume_restrict_source hD hF c).trans (ch30ChartLebesgue_eq_ambient_map c)

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch30ChartLebesgue_eq_ambient_map
#print axioms CannasHarness.Delzant.ch30ChartLebesgue_overlap
#print axioms CannasHarness.Delzant.ch30AtlasVolume_existsUnique
#print axioms CannasHarness.Delzant.ch30AtlasVolume_restrict_source_eq_ambient_map
