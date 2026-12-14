import CannasHarness.Chapter28NativeCyclicStratumCharts

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1700000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology IsManifold
open scoped ContDiff Manifold
namespace CannasHarness.Chapter28NativeCyclicStratumChartJets
open CannasHarness.Chapter28NativeCyclicStratumCharts

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M]
local notation "IE" => 𝓘(ℝ,E)

variable {S : Set M} {f : M → M} {p : S}
local notation "K" => nativeCyclicStratumModel (E:=E) f p
local notation "IK" => 𝓘(ℝ,K)

/-- The actual original local chart's smooth ambient extension,
defined by projection of the ambient coordinates in the same model. -/
def cyclicStratumAmbientReadout (A : ActualCyclicStratumChart (E:=E) S f p) : M → K :=
  A.projection ∘ A.ambient

/-- The original ambient inclusion of the genuine inverse chart,
not a map into a second model stratum. -/
def cyclicStratumActualParameter (A : ActualCyclicStratumChart (E:=E) S f p) : K → M :=
  Subtype.val ∘ A.chart.symm

theorem cyclicStratumAmbientReadout_contMDiffOn (A : ActualCyclicStratumChart (E:=E) S f p) :
    ContMDiffOn IE IK ∞ (cyclicStratumAmbientReadout A) A.ambient.source :=
  A.projection.contMDiff.comp_contMDiffOn A.ambient_smooth

theorem cyclicStratumActualParameter_contMDiffOn (A : ActualCyclicStratumChart (E:=E) S f p) :
    ContMDiffOn IK IE ∞ (cyclicStratumActualParameter A) A.chart.target := by
  have hIn : MapsTo (Submodule.subtypeL K) A.chart.target A.ambient.target := by
    intro v hv
    rw [A.target_eq] at hv
    exact hv
  have hM := A.ambient_inverse_smooth.comp (Submodule.subtypeL K).contMDiff.contMDiffOn hIn
  exact hM.congr (fun v hv ↦ A.inverse_formula v hv)

/-- At the actual original center the smooth ambient extension
really has the finite-jet model's projection as its native derivative. -/
theorem cyclicStratumAmbientReadout_hasMFDerivAt (A : ActualCyclicStratumChart (E:=E) S f p) :
    HasMFDerivAt IE IK (cyclicStratumAmbientReadout A) (p:M) A.projection := by
  have hP : HasMFDerivAt IE IK (A.projection : E → K) (A.ambient p) A.projection :=
    A.projection.hasFDerivAt.hasMFDerivAt
  exact (hP.comp (p:M) A.ambient_jet).congr_mfderiv (ContinuousLinearMap.comp_id _)

/-- The genuine parametrization of the inherited actual subtype
has as native ambient center jet the literal fixed-space inclusion. -/
theorem cyclicStratumActualParameter_hasMFDerivAt (A : ActualCyclicStratumChart (E:=E) S f p) :
    HasMFDerivAt IK IE (cyclicStratumActualParameter A) (0:K) (Submodule.subtypeL K) := by
  have ht : (0:K) ∈ A.chart.target := A.center_chart_zero ▸ A.chart.map_source A.center_chart
  have hJ : HasMFDerivAt IK IE ((Submodule.subtypeL K) : K → E) (0:K) (Submodule.subtypeL K) :=
    (Submodule.subtypeL K).hasFDerivAt.hasMFDerivAt
  have hp' : HasMFDerivAt IE IE A.ambient.symm ((Submodule.subtypeL K) (0:K)) (ContinuousLinearMap.id ℝ E) :=
    (map_zero (Submodule.subtypeL K)).symm ▸ A.ambient_inverse_jet
  have hc := (hp'.comp (0:K) hJ).congr_mfderiv (ContinuousLinearMap.id_comp _)
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [A.chart.open_target.mem_nhds ht] with v hv
  exact A.inverse_formula v hv

#print axioms cyclicStratumAmbientReadout_contMDiffOn
#print axioms cyclicStratumActualParameter_contMDiffOn
#print axioms cyclicStratumAmbientReadout_hasMFDerivAt
#print axioms cyclicStratumActualParameter_hasMFDerivAt
end CannasHarness.Chapter28NativeCyclicStratumChartJets
