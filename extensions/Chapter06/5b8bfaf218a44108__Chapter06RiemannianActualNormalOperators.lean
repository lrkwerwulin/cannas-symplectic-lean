import CannasHarness.Chapter06RiemannianNormalChartGram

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

theorem chartActualMetricNormalOperator_smooth (p : X) :
    ContMDiffOn IF 𝓘(ℝ,Q →L[ℝ] E) ∞ (chartActualMetricNormalOperator h G p)
      (normalQuotientPatch h p) := by
  let T := normalQuotientPatch h p
  let D : X → F →L[ℝ] E := derivativeInChosenCharts (F := F) (E := E) i p
  let c := extChartAt IE (i p)
  let g : E → Gram E := chartGram G (i p)
  let b : X → Gram E := fun x => g (c (i x))
  have hD : ContMDiffOn IF 𝓘(ℝ,F →L[ℝ] E) ∞ D T :=
    (actualChartDerivative_smooth (F := F) (E := E) h.smooth p (i p)).mono (fun _ hx => hx.1)
  have hb : ContMDiffOn IF 𝓘(ℝ,Gram E) ∞ b T := chart_actual_Gram_on_normal_patch_smooth h G p
  let S : Set ((F →L[ℝ] E) × Gram E) := {r | (inducedTangentGram r.1 r.2).IsInvertible}
  have hR : ContDiffOn ℝ ∞ (fun r : (F →L[ℝ] E) × Gram E => metricNormalResidual r.1 r.2) S :=
    metricNormalResidual_smooth contDiffOn_fst contDiffOn_snd (fun _ hz => hz)
  have hP : ContMDiffOn IF 𝓘(ℝ,(F →L[ℝ] E) × Gram E) ∞ (fun x => (D x,b x)) T := hD.prodMk_space hb
  have hJ : ContMDiffOn IF 𝓘(ℝ,E →L[ℝ] E) ∞ (fun x => metricNormalResidual (D x) (b x)) T :=
    hR.contMDiffOn.comp hP (fun x hx => chartTangentMetric_invertible_on_normal_patch h G p x hx)
  exact hJ.clm_comp (contMDiffOn_const (c := fixedNormalInclusion h p))

#print axioms chartActualMetricNormalOperator_smooth

end CannasHarness.Smooth.Ch06RiemannianCoordinates
