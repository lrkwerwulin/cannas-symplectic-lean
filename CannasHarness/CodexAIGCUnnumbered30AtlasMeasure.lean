import CannasHarness.CodexAIGCUnnumbered29VertexAtlas
import CannasHarness.CodexAIGCUnnumbered29Hausdorff
import CannasHarness.CodexAIGCUnnumbered30OpenCoverGlue
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex

/-! Actual local Lebesgue measures and their conditional gluing on the
genuine Delzant quotient, not a new geometry or a global Liouville theorem. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology
namespace CannasHarness.Delzant

variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local notation "Q" => ch29KernelOrbitQuotient v bounds
local instance : MeasurableSpace (ch29KernelOrbitQuotient v bounds) := borel _
local instance : BorelSpace (ch29KernelOrbitQuotient v bounds) := ⟨rfl⟩

/-- The literal map from the target subtype to the actual quotient. -/
def ch30ChartLebesgueInverse (c : Ch29VertexChartData v bounds) :
    (ch29VertexPartialHomeomorph c).target → Q :=
  Subtype.val ∘ (ch29VertexPartialHomeomorph c).toHomeomorphSourceTarget.symm

theorem ch30ChartLebesgueInverse_measurable (c : Ch29VertexChartData v bounds) :
    Measurable (ch30ChartLebesgueInverse c) :=
  (continuous_subtype_val.comp
    (ch29VertexPartialHomeomorph c).toHomeomorphSourceTarget.symm.continuous).measurable

/-- Extend each chart measure by zero to the actual quotient. -/
def ch30ChartLebesgue (c : Ch29VertexChartData v bounds) : Measure Q :=
  Measure.map (ch30ChartLebesgueInverse c)
    ((volume : Measure (Fin n → ℂ)).comap Subtype.val)

theorem ch30ChartLebesgue_restrict_source (c : Ch29VertexChartData v bounds) :
    (ch30ChartLebesgue c).restrict (ch29VertexPartialHomeomorph c).source =
      ch30ChartLebesgue c := by
  let e := ch29VertexPartialHomeomorph c
  have hpre : ch30ChartLebesgueInverse c ⁻¹' e.source = univ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => (e.toHomeomorphSourceTarget.symm x).property⟩
  unfold ch30ChartLebesgue
  rw [Measure.restrict_map (ch30ChartLebesgueInverse_measurable c) e.open_source.measurableSet,
    hpre, Measure.restrict_univ]

private theorem ch30VertexAtlas_openCover
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    (⋃ c : Ch29VertexChartData v bounds, (ch29VertexPartialHomeomorph c).source) = (univ : Set Q) := by
  apply eq_univ_of_forall
  intro q
  obtain ⟨p,hp,f,b,hb,hact,hu⟩ := ch29EveryOrbit_mem_vertexQuotientPatch v bounds hD hF q
  let c : Ch29VertexChartData v bounds := ⟨p,hp,f,b,hb,hact⟩
  exact mem_iUnion.mpr ⟨c, (ch29VertexPartialHomeomorph_source c).symm ▸ hu⟩

private theorem ch30VertexChartData_nonempty
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    Nonempty (Ch29VertexChartData v bounds) := by
  obtain ⟨s,hs,he⟩ := hD.1
  obtain ⟨x,hx⟩ := (Finset.coe_nonempty.mpr hs).convexHull (𝕜 := ℝ)
  have hxp : x ∈ halfspacePolytope v bounds := he.symm ▸ hx
  obtain ⟨z,hz,-⟩ := ch29Exists_zeroLevel_with_moment v bounds x hxp
  let q : Q := Quotient.mk _ ⟨z,hz⟩
  have hq : q ∈ ⋃ c : Ch29VertexChartData v bounds, (ch29VertexPartialHomeomorph c).source := by
    rw [ch30VertexAtlas_openCover hD hF]
    trivial
  obtain ⟨c,_⟩ := mem_iUnion.mp hq
  exact ⟨c⟩

/-- If actual local chart restrictions agree on overlaps, there is a unique
Borel measure extending every chart's Lebesgue measure. -/
theorem ch30AtlasLebesgue_existsUnique
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (hcompat : ∀ c c' : Ch29VertexChartData v bounds,
      (ch30ChartLebesgue c).restrict ((ch29VertexPartialHomeomorph c).source ∩
        (ch29VertexPartialHomeomorph c').source) =
      (ch30ChartLebesgue c').restrict ((ch29VertexPartialHomeomorph c).source ∩
        (ch29VertexPartialHomeomorph c').source)) :
    ∃! μ : Measure Q, ∀ c : Ch29VertexChartData v bounds,
      μ.restrict (ch29VertexPartialHomeomorph c).source = ch30ChartLebesgue c := by
  letI := ch29KernelOrbitQuotient_secondCountableTopology v bounds
  letI := ch30VertexChartData_nonempty hD hF
  simpa only [ch30ChartLebesgue_restrict_source] using
    ch30GlueMeasures_existsUnique_openCover
      (fun c : Ch29VertexChartData v bounds => (ch29VertexPartialHomeomorph c).source)
      ch30ChartLebesgue (fun c => (ch29VertexPartialHomeomorph c).open_source)
      (ch30VertexAtlas_openCover hD hF) hcompat

/-- Any measurable set which is null in every actual chart has zero
global measure for the measure agreeing with all chart measures. -/
theorem ch30AtlasMeasure_null_of_chartNull
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (μ : Measure Q)
    (hagree : ∀ c : Ch29VertexChartData v bounds,
      μ.restrict (ch29VertexPartialHomeomorph c).source = ch30ChartLebesgue c)
    {s : Set Q} (hs : MeasurableSet s)
    (hnull : ∀ c : Ch29VertexChartData v bounds, ch30ChartLebesgue c s = 0) :
    μ s = 0 := by
  letI := ch29KernelOrbitQuotient_secondCountableTopology v bounds
  letI := ch30VertexChartData_nonempty hD hF
  obtain ⟨ν,hν,huniq⟩ := ch30GlueMeasures_existsUnique_openCover
    (fun c : Ch29VertexChartData v bounds => (ch29VertexPartialHomeomorph c).source)
    (fun _ => (0 : Measure Q)) (fun c => (ch29VertexPartialHomeomorph c).open_source)
    (ch30VertexAtlas_openCover hD hF) (fun _ _ => by simp)
  have hzero : μ.restrict s = 0 := by
    apply (huniq (μ.restrict s) ?_).trans (huniq 0 (fun _ => rfl)).symm
    intro c
    let e := ch29VertexPartialHomeomorph c
    have he : MeasurableSet e.source := e.open_source.measurableSet
    change (μ.restrict s).restrict e.source = (0 : Measure Q).restrict e.source
    rw [Measure.restrict_restrict he, inter_comm, ← Measure.restrict_restrict hs, hagree c,
      Measure.restrict_eq_zero.mpr (hnull c), Measure.restrict_zero]
  exact Measure.restrict_eq_zero.mp hzero

end CannasHarness.Delzant

#print axioms CannasHarness.Delzant.ch30ChartLebesgue
#print axioms CannasHarness.Delzant.ch30ChartLebesgue_restrict_source
#print axioms CannasHarness.Delzant.ch30AtlasLebesgue_existsUnique
#print axioms CannasHarness.Delzant.ch30AtlasMeasure_null_of_chartNull
