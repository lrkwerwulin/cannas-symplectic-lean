import CannasHarness.Chapter28NativeCyclicStratumChartJets

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCyclicStratumWindowManifold
open CannasHarness.Chapter28NativeCyclicStratumCharts
open CannasHarness.Chapter28NativeCyclicStratumChartJets

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
variable {S : Set M} {f : M → M} {p : S}
local notation "K" => nativeCyclicStratumModel (E:=E) f p
local notation "IK" => 𝓘(ℝ,K)
local notation "IE" => 𝓘(ℝ,E)

/-- A real native charted space on this ACTUAL open window in the
literal stratum, with its inherited subtype topology. The model is
its actual fixed subspace; the chart is the previously proved map. -/
@[implicit_reducible]
def cyclicStratumWindowChartedSpace (A : ActualCyclicStratumChart (E:=E) S f p) :
    ChartedSpace K A.chart.source := by
  letI : Nonempty A.chart.source := ⟨⟨p,A.center_chart⟩⟩
  exact A.chart.isOpenEmbedding_restrict.singletonChartedSpace

theorem cyclicStratumWindow_isManifold (A : ActualCyclicStratumChart (E:=E) S f p) :
    letI := cyclicStratumWindowChartedSpace A
    IsManifold IK ∞ A.chart.source := by
  letI : Nonempty A.chart.source := ⟨⟨p,A.center_chart⟩⟩
  exact A.chart.isOpenEmbedding_restrict.isManifold_singleton

theorem cyclicStratumWindow_chartAt_eq (A : ActualCyclicStratumChart (E:=E) S f p) (q : A.chart.source) :
    letI := cyclicStratumWindowChartedSpace A
    (chartAt K q : A.chart.source → K) = fun r : A.chart.source ↦ A.chart (r:S) := rfl

/-- The actual inherited-subtype inclusion of the window into the
original M is native C∞ for the installed native window structure. -/
theorem cyclicStratumWindow_inclusion_contMDiff (A : ActualCyclicStratumChart (E:=E) S f p) :
    letI := cyclicStratumWindowChartedSpace A
    ContMDiff IK IE ∞ (fun q : A.chart.source ↦ ((q:S):M)) := by
  letI : ChartedSpace K A.chart.source := cyclicStratumWindowChartedSpace A
  letI : IsManifold IK ∞ A.chart.source := cyclicStratumWindow_isManifold A
  let F : A.chart.source → K := fun r ↦ A.chart (r:S)
  have hF : ContMDiff IK IK ∞ F := by
    intro q
    have he : (chartAt K q : A.chart.source → K) = F := cyclicStratumWindow_chartAt_eq A q
    rw [← he]
    exact contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas (I:=IK) q) (mem_chart_source K q)
  have hT (q : A.chart.source) : F q ∈ A.chart.target := A.chart.map_source q.property
  have hs := (cyclicStratumActualParameter_contMDiffOn A).comp_contMDiff hF hT
  have he : cyclicStratumActualParameter A ∘ F = (fun q : A.chart.source ↦ ((q:S):M)) := by
    funext q
    exact congrArg (fun r : S ↦ (r:M)) (A.chart.left_inv q.property)
  exact he ▸ hs

#print axioms cyclicStratumWindow_isManifold
#print axioms cyclicStratumWindow_chartAt_eq
#print axioms cyclicStratumWindow_inclusion_contMDiff
end CannasHarness.Chapter28NativeCyclicStratumWindowManifold
