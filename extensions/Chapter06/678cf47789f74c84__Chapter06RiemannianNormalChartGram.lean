import CannasHarness.Chapter06RiemannianActualNormalOperatorDefs

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 520000
set_option maxSynthPendingDepth 5
set_option synthInstance.maxHeartbeats 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Filter Topology Manifold Bundle
open scoped ContDiff Manifold
open CannasHarness.Ch06NormalQuotient
namespace CannasHarness.Smooth.Ch06RiemannianCoordinates

variable {E F X M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace X] [ChartedSpace F X] [IsManifold 𝓘(ℝ,F) ∞ X]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "IF" => 𝓘(ℝ,F)
local notation "IE" => 𝓘(ℝ,E)
local notation "Q" => QuotientModel E F

variable {i : X → M} (h : NativeImmersion (F := F) (E := E) i) (G : SmoothRiemannianMetric E M)

omit [FiniteDimensional ℝ F] in
theorem chart_actual_Gram_on_normal_patch_smooth (p : X) :
    ContMDiffOn IF 𝓘(ℝ,Gram E) ∞
      (fun x : X => chartGram G (i p) (extChartAt IE (i p) (i x))) (normalQuotientPatch h p) := by
  let T := normalQuotientPatch h p
  let c := extChartAt IE (i p)
  let g := chartGram G (i p)
  have hc : ContMDiffOn IE IE ∞ c c.source := by
    simpa only [c,extChartAt_source] using (contMDiffOn_extChartAt (I := IE) (x := i p) (n := ∞))
  have hS : MapsTo i T c.source := fun x hx => by
    change i x ∈ (extChartAt IE (i p)).source
    rw [extChartAt_source]
    exact hx.1.2
  have hX : ContMDiffOn IF IE ∞ (c ∘ i) T := hc.comp h.smooth.contMDiffOn hS
  exact (chartGram_smooth G (i p)).contMDiffOn.comp hX (fun x hx => c.map_source (hS hx))

#print axioms chart_actual_Gram_on_normal_patch_smooth

end CannasHarness.Smooth.Ch06RiemannianCoordinates
