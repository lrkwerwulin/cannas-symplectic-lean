import CannasHarness.Chapter29FixedPredicateLevelCharts

/-! A genuine native global smooth atlas on the GIVEN predicate subtype,
using one fixed model and inherited topology. No replacement topology
or assumed global manifold is introduced. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set
open scoped Topology ContDiff Manifold
namespace CannasHarness.Chapter29PredicateLevelGlobalAtlas
open CannasHarness.Chapter29SmoothAmbientSubmersionChart
open CannasHarness.Chapter29FixedPredicateLevelCharts
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup H] [NormedSpace ℝ H]
  {f : E→F} {p : E→Prop}
  (hp : ∀x,p x↔f x=0)
  (L : {x : E // p x}→(E→L[ℝ]F))
  (C : ∀z : {x : E // p x},SmoothAmbientSubmersionChart f (L z) z.val)
  (A : ∀z : {x : E // p x},(L z).ker≃L[ℝ]H)

/-- Native ChartedSpace on the ORIGINAL subtype. Its topology is an
input instance and is NEVER replaced by a chart-generated topology. -/
@[reducible]
def predicateLevelChartedSpace : ChartedSpace H {x : E // p x} where
  atlas := Set.range (fun z : {x : E // p x}↦fixedPredicateLevelChart (C z) (A z) hp z.property)
  chartAt z := fixedPredicateLevelChart (C z) (A z) hp z.property
  mem_chart_source z := fixedPredicateLevelChart_center_mem (C z) (A z) hp z.property
  chart_mem_atlas z := ⟨z,rfl⟩

/-- Actual smooth transition proof installs the native IsManifold
class for that exact global atlas, including the empty-subtype case. -/
theorem predicateLevelIsManifold :
    letI := predicateLevelChartedSpace hp L C A
    IsManifold 𝓘(ℝ,H) ∞ {x : E // p x} := by
  letI := predicateLevelChartedSpace hp L C A
  apply isManifold_of_contDiffOn
  rintro e e' ⟨z,rfl⟩ ⟨w,rfl⟩
  simpa only [mfld_simps] using
    fixedPredicateLevelChart_transition_smooth (C z) (A z) hp z.property (C w) (A w) w.property

/-- Explicit native instance bundle for clients: both classes are
constructed rather than merely requested as hypotheses. -/
structure PredicateLevelManifold where
  chartedSpace : ChartedSpace H {x : E // p x}
  isManifold : @IsManifold ℝ _ H _ _ H _ 𝓘(ℝ,H) ∞ {x : E // p x} _ chartedSpace

/-- A completed actual native global manifold structure, with the
pre-existing subtype topology and supplied *constructed* local data. -/
def predicateLevelManifold : PredicateLevelManifold (p := p) (H := H) :=
  ⟨predicateLevelChartedSpace hp L C A,predicateLevelIsManifold hp L C A⟩

end CannasHarness.Chapter29PredicateLevelGlobalAtlas
