import CannasHarness.Chapter06RiemannianActualNormalOperators
import CannasHarness.Chapter06RiemannianNormalSumIsomorphism
import CannasHarness.Chapter06RiemannianExponentialEndpoint
import CannasHarness.Chapter06RiemannianNativeGeodesicGerm

/-! The actual normal shooting model has invertible derivative at
the zero section. The formula uses the original parametrization,
the true metric-normal lift, and the actual exponential. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1050000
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

def normalPhaseModel (p : X) (z : F × Q) : E × E :=
  let x := (extChartAt IF p).symm z.1
  (extChartAt IE (i p) (i x),chartActualMetricNormalOperator h G p x z.2)

omit [FiniteDimensional ℝ F] [T2Space M] in
theorem normalPhaseModel_zero (p : X) :
    normalPhaseModel h G p (extChartAt IF p p,0) = (extChartAt IE (i p) (i p),0) := by
  have hp : p ∈ (extChartAt IF p).source := mem_extChartAt_source p
  unfold normalPhaseModel
  rw [(extChartAt IF p).left_inv hp]
  change (extChartAt IE (i p) (i p),chartActualMetricNormalOperator h G p p 0) =
    (extChartAt IE (i p) (i p),0)
  rw [map_zero]

theorem normalPhaseModel_contDiffAt (p : X) :
    ContDiffAt ℝ ∞ (normalPhaseModel h G p) (extChartAt IF p p,0) := by
  let c := extChartAt IF p
  let b := extChartAt IE (i p)
  let x0 : F × Q := (c p,0)
  let Xq : F × Q → X := fun z => c.symm z.1
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hq : c p ∈ c.target := c.map_source hp
  have hf : ContMDiffAt 𝓘(ℝ,F × Q) IF ∞ (Prod.fst : F × Q → F) x0 :=
    (ContinuousLinearMap.fst ℝ F Q).contDiff.contMDiff.contMDiffAt
  have hX : ContMDiffAt 𝓘(ℝ,F × Q) IF ∞ Xq x0 :=
    ((contMDiffOn_extChartAt_symm (I := IF) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hq)).comp x0 hf
  have hX0 : Xq x0 = p := c.left_inv hp
  have hb : ContMDiffAt IE IE ∞ b (i p) := by
    have hp' : i p ∈ (chartAt E (i p)).source := mem_chart_source E (i p)
    exact (contMDiffOn_extChartAt (I := IE) (x := i p) (n := ∞)).contMDiffAt
      ((chartAt E (i p)).open_source.mem_nhds hp')
  have hbi := hb.comp (x := p) h.smooth.contMDiffAt
  have hbX := hbi.comp_of_eq hX hX0
  have hD : ContMDiffAt IF 𝓘(ℝ,Q →L[ℝ] E) ∞
      (chartActualMetricNormalOperator h G p) p :=
    (chartActualMetricNormalOperator_smooth h G p).contMDiffAt
      ((normalQuotientPatch_open h p).mem_nhds (normalQuotientPatch_center h p))
  have hDX := hD.comp_of_eq hX hX0
  have hs : ContMDiffAt 𝓘(ℝ,F × Q) 𝓘(ℝ,Q) ∞ (Prod.snd : F × Q → Q) x0 :=
    (ContinuousLinearMap.snd ℝ F Q).contDiff.contMDiff.contMDiffAt
  exact (hbX.prodMk_space (hDX.clm_apply hs)).contDiffAt

theorem normalPhaseModel_fderiv (p : X) :
    let q := extChartAt IF p p
    fderiv ℝ (normalPhaseModel h G p) (q,0) =
      ((derivativeInChosenCharts (F := F) (E := E) i p p).comp (ContinuousLinearMap.fst ℝ F Q)).prod
      ((chartActualMetricNormalOperator h G p p).comp (ContinuousLinearMap.snd ℝ F Q)) := by
  let c := extChartAt IF p
  let b := extChartAt IE (i p)
  let x0 : F × Q := (c p,0)
  let Xq : F × Q → X := fun z => c.symm z.1
  let L : F × Q → (Q →L[ℝ] E) := fun z => chartActualMetricNormalOperator h G p (Xq z)
  have hp : p ∈ c.source := mem_extChartAt_source p
  have hq : c p ∈ c.target := c.map_source hp
  have hf : ContMDiffAt 𝓘(ℝ,F × Q) IF ∞ (Prod.fst : F × Q → F) x0 :=
    (ContinuousLinearMap.fst ℝ F Q).contDiff.contMDiff.contMDiffAt
  have hX : ContMDiffAt 𝓘(ℝ,F × Q) IF ∞ Xq x0 :=
    ((contMDiffOn_extChartAt_symm (I := IF) (n := ∞) p).contMDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hq)).comp x0 hf
  have hX0 : Xq x0 = p := c.left_inv hp
  have hL : ContDiffAt ℝ ∞ L x0 :=
    (((chartActualMetricNormalOperator_smooth h G p).contMDiffAt
      ((normalQuotientPatch_open h p).mem_nhds (normalQuotientPatch_center h p))).comp_of_eq hX hX0).contDiffAt
  have hL0 : L x0 = chartActualMetricNormalOperator h G p p :=
    congrArg (chartActualMetricNormalOperator h G p) hX0
  have hL' := (hL.differentiableAt (by simp)).hasFDerivAt
  have hS := (ContinuousLinearMap.snd ℝ F Q).hasFDerivAt (x := x0)
  have h2 := hL'.clm_apply hS
  change HasFDerivAt (fun z : F × Q => L z z.2)
    ((L x0).comp (ContinuousLinearMap.snd ℝ F Q) + (fderiv ℝ L x0).flip 0) x0 at h2
  rw [hL0,map_zero,add_zero] at h2
  let φ : F → E := b ∘ i ∘ c.symm
  have hφSmooth : ContDiffAt ℝ ∞ φ (c p) := by
    have hB : ContMDiffAt IE IE ∞ b (i p) :=
      (contMDiffOn_extChartAt (I := IE) (x := i p) (n := ∞)).contMDiffAt
        ((chartAt E (i p)).open_source.mem_nhds (mem_chart_source E (i p)))
    have hC : ContMDiffAt IF IF ∞ c.symm (c p) :=
      (contMDiffOn_extChartAt_symm (I := IF) (n := ∞) p).contMDiffAt
        ((isOpen_extChartAt_target p).mem_nhds hq)
    exact ((hB.comp (x := p) h.smooth.contMDiffAt).comp_of_eq hC (c.left_inv hp)).contDiffAt
  have hDer : fderiv ℝ φ (c p) = derivativeInChosenCharts (F := F) (E := E) i p p := rfl
  have hFst := (ContinuousLinearMap.fst ℝ F Q).hasFDerivAt (x := x0)
  have h1 := (hφSmooth.differentiableAt (by simp)).hasFDerivAt.comp x0 hFst
  rw [hDer] at h1
  exact (h1.prodMk h2).fderiv

/-- The actual normal exponential coordinate model has an invertible
derivative at every zero; all ingredients are the original geometric
ones, including the chosen chart's real quotient model. -/
theorem normalExpModel_at_zero_invertible (p : X) (A : ActualChartSprayGerm G (i p)) :
    (fderiv ℝ (A.exp ∘ normalPhaseModel h G p) (extChartAt IF p p,0)).IsInvertible := by
  let q := extChartAt IF p p
  let y := extChartAt IE (i p) (i p)
  let P : F × Q →L[ℝ] F := ContinuousLinearMap.fst ℝ F Q
  let S : F × Q →L[ℝ] Q := ContinuousLinearMap.snd ℝ F Q
  let D := derivativeInChosenCharts (F := F) (E := E) i p p
  let N := chartActualMetricNormalOperator h G p p
  let B := chartGram G (i p) y
  let sp := chosenSplit h p
  have hp : p ∈ normalQuotientPatch h p := normalQuotientPatch_center h p
  have hI := chartTangentMetric_invertible_on_normal_patch h G p p hp
  have hA := (A.exp_smooth.contDiffAt (A.unitDomain_open.mem_nhds A.zero_in_unitDomain)).differentiableAt (by simp)
  have hF := (normalPhaseModel_contDiffAt h G p).differentiableAt (by simp)
  have hA' : HasFDerivAt A.exp (fderiv ℝ A.exp (y,0)) (normalPhaseModel h G p (q,0)) :=
    (normalPhaseModel_zero h G p).symm ▸ hA.hasFDerivAt
  have hComp := hA'.comp (q,0) hF.hasFDerivAt
  have hD := hComp.fderiv
  rw [normalPhaseModel_fderiv h G p] at hD
  let c := sp.quotientCoordinates (normalQuotientPatch_invertible h p hp)
  let L := metricTangentNormalSumEquiv D (chosenChartDerivative_center_injective h p) B hI c
  refine ⟨L,?_⟩
  rw [hD]
  apply ContinuousLinearMap.ext
  rintro ⟨u,v⟩
  change L (u,v) = fderiv ℝ A.exp (y,0) (D u,N v)
  rw [A.exp_deriv A.zero_in_unitDomain,metricTangentNormalSumEquiv_apply]
  congr 1
  change metricNormalQuotientLiftL D B hI (c.symm v) = N v
  rw [show c.symm v = Submodule.Quotient.mk (fixedNormalInclusion h p v) from
    sp.quotientCoordinates_symm (normalQuotientPatch_invertible h p hp) v]
  rfl

#print axioms normalPhaseModel_fderiv
#print axioms normalExpModel_at_zero_invertible
end CannasHarness.Smooth.Ch06RiemannianCoordinates
