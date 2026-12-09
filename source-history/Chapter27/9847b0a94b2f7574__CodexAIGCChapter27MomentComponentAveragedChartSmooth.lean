import CannasHarness.CodexAIGCChapter27MomentComponentAveragedSpatialStep

/-! Cannas da Silva, January 2006, Homework 21(2–3), pp.174–175,
PDF182:b004 and PDF183:b001–b002. The actual weighted Haar coordinate
map has its genuine all-order integrated Taylor data on one open
ball. No smooth inverse or embedded fixed submanifold is asserted. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set Filter ChartedSpace TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology MeasureTheory

namespace CannasHarness.Smooth.Ch27MomentComponentAveragedChartSmooth

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentTangentRepresentation Ch27MomentComponentClosedTangentKernel
open Ch27MomentComponentInvariantChartNeighborhood Ch27MomentComponentWeightedChartHaar
open Ch27MomentComponentWeightedChartSpatialBound Ch27MomentComponentWeightedSpatialOrders
open Ch27MomentComponentAveragedChartDerivative Ch27MomentComponentAveragedSpatialStep

section Taylor

variable {H E F : Type*} [MeasurableSpace H]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- Actual coefficientwise Bochner integration creates smooth Taylor
data once every integrated coefficient has the genuine successor
derivative. The only rearrangement is by a bounded linear curry map. -/
theorem integratedSpatialOrders_hasFTaylorSeriesUpToOn (ν : Measure H)
    (f : H → E → F) (O : Set E)
    (hi : ∀ (k : ℕ) (y : E), y ∈ O →
      Integrable (fun g : H ↦ iteratedFDeriv ℝ k (f g) y) ν)
    (hd : ∀ (k : ℕ) (y : E), y ∈ O →
      HasFDerivAt (fun v ↦ ∫ g : H, iteratedFDeriv ℝ k (f g) v ∂ν)
        (∫ g : H, fderiv ℝ (iteratedFDeriv ℝ k (f g)) y ∂ν) y) :
    HasFTaylorSeriesUpToOn ∞ (fun y ↦ ∫ g : H, f g y ∂ν)
      (fun y k ↦ ∫ g : H, iteratedFDeriv ℝ k (f g) y ∂ν) O := by
  let P : E → FormalMultilinearSeries ℝ E F :=
    fun y k ↦ ∫ g : H, iteratedFDeriv ℝ k (f g) y ∂ν
  change HasFTaylorSeriesUpToOn ∞ (fun y ↦ ∫ g : H, f g y ∂ν) P O
  constructor
  · intro y hy
    change (∫ g : H, iteratedFDeriv ℝ 0 (f g) y ∂ν).curry0 =
      ∫ g : H, f g y ∂ν
    simpa only [ContinuousMultilinearMap.curry0_apply, iteratedFDeriv_zero_apply] using
      (ContinuousMultilinearMap.integral_apply (hi 0 y hy) (0 : Fin 0 → E))
  · intro k _hk y hy
    let T := (E [×k]→L[ℝ] F)
    let V := (E [×(k+1)]→L[ℝ] F)
    let L : V →L[ℝ] (E →L[ℝ] T) :=
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ E) F).toLinearIsometry.toContinuousLinearMap
    have hLin (g : H) :
        fderiv ℝ (iteratedFDeriv ℝ k (f g)) y =
          L (iteratedFDeriv ℝ (k+1) (f g) y) :=
      congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (n := k) (f := f g)) y
    have hInt : (∫ g : H, fderiv ℝ (iteratedFDeriv ℝ k (f g)) y ∂ν) =
        L (∫ g : H, iteratedFDeriv ℝ (k+1) (f g) y ∂ν) := by
      calc
        _ = ∫ g : H, L (iteratedFDeriv ℝ (k+1) (f g) y) ∂ν :=
          integral_congr_ae (Eventually.of_forall hLin)
        _ = _ :=
          ContinuousLinearMap.integral_comp_comm (𝕜 := ℝ) (E := V) (Fₗ := E →L[ℝ] T)
            (μ := ν) (φ := fun g : H ↦ iteratedFDeriv ℝ (k+1) (f g) y) L (hi (k+1) y hy)
    exact ((hd k y hy).congr_fderiv hInt).hasFDerivWithinAt
  · intro k _hk y hy
    exact (hd k y hy).continuousAt.continuousWithinAt

end Taylor

private theorem compactJointSlice_integrable {H E V : Type*}
    [TopologicalSpace H] [T2Space H] [CompactSpace H] [MeasurableSpace H] [BorelSpace H]
    [TopologicalSpace E] [NormedAddCommGroup V]
    (ν : Measure H) [IsFiniteMeasure ν] (L : H × E → V) (y : E)
    (hL : ∀ g : H, ContinuousAt L (g,y)) :
    Integrable (fun g : H ↦ L (g,y)) ν := by
  let ι : H → H × E := fun g ↦ (g,y)
  have hι : Continuous ι := continuous_id.prodMk continuous_const
  have hC : Continuous (L ∘ ι) := by
    apply continuous_iff_continuousAt.mpr
    intro g
    have hιg : ContinuousAt ι g := hι.continuousAt
    exact (hL g).comp_of_eq hιg rfl
  exact integrableOn_univ.mp
    (hC.continuousOn.integrableOn_compact (μ := ν) isCompact_univ)

section Actual

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- On a genuine open coordinate ball of the authentic invariant
chart image, the actual weighted Haar average is smooth and every
ordinary iterated derivative is the integral of the corresponding
actual spatial order. -/
theorem actualMomentAveragedChartInCoordinates_smooth_allOrders (n : ℕ) :
    letI := periodOneTorusChartedSpace n
    letI := periodOneTorus_lieGroup n
    ∀ (ψ : SmoothAction (TorusVector n) (PeriodOneGroup n) E M)
      (w : SymplecticForm E M) (μ : M → TorusVector n →L[ℝ] ℝ)
      (hm : IsMomentMap ψ w μ) (X : TorusVector n) (p : M)
      (hp : (show E →L[ℝ] ℝ from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (fun q : M ↦ μ q X) p) = 0),
      let H := torusGeneratedClosedSubgroup X
      let e := chartAt E p
      let R := criticalTorusTangentRepresentation n ψ w μ hm X p hp
      let F := weightedChartInCoordinates ψ H R p
      let A := actualMomentAveragedChartInCoordinates n ψ w μ hm X p hp
      letI : MeasurableSpace H := borel H
      let ν := normalizedTorusSubgroupHaar X
      ∃ r > 0, Metric.ball (e p) r ⊆ e '' subgroupActionCore ψ H e.source ∧
        ContDiffOn ℝ ∞ A (Metric.ball (e p) r) ∧
        ∀ (k : ℕ) (y : E), y ∈ Metric.ball (e p) r →
          iteratedFDeriv ℝ k A y = ∫ g : H, iteratedFDeriv ℝ k (F g) y ∂ν := by
  letI := periodOneTorusChartedSpace n
  letI := periodOneTorus_lieGroup n
  intro ψ w μ hm X p hp
  let H := torusGeneratedClosedSubgroup X
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  letI : CompactSpace (PeriodOneGroup n) :=
    (show CompactSpace (Fin n → AddCircle (1 : ℝ)) from inferInstance)
  have hclosed : IsClosed (torusGeneratedClosedSubgroup X : Set (PeriodOneGroup n)) := by
    rw [torusGeneratedClosedSubgroup_coe]
    exact isClosed_closure
  letI : CompactSpace H := isCompact_iff_compactSpace.mp hclosed.isCompact
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let ν : Measure H := normalizedTorusSubgroupHaar X
  letI : IsProbabilityMeasure ν := (normalizedTorusSubgroupHaar_probability X).1
  let e := chartAt E p
  let R := criticalTorusTangentRepresentation n ψ w μ hm X p hp
  let F : H → E → E := weightedChartInCoordinates ψ H R p
  let A := actualMomentAveragedChartInCoordinates n ψ w μ hm X p hp
  let I : Set E := e '' subgroupActionCore ψ H e.source
  obtain ⟨r,hr,hOI,hd⟩ := actualMomentAveragedSpatialOrder_hasFDerivAt n ψ w μ hm X p hp
  let O : Set E := Metric.ball (e p) r
  have hO : IsOpen O := Metric.isOpen_ball
  have hR : Continuous (fun g : H ↦ (show E →L[ℝ] E from R g)) :=
    criticalTorusTangentRepresentation_coe_continuous n ψ w μ hm X p hp
  have hi (k : ℕ) (y : E) (hy : y ∈ O) :
      Integrable (fun g : H ↦ iteratedFDeriv ℝ k (F g) y) ν := by
    let V := (E [×k]→L[ℝ] E)
    let L : H × E → V := fun b ↦ iteratedFDeriv ℝ k (F b.1) b.2
    have hL (g : H) : ContinuousAt L (g,y) :=
      weightedChartIteratedSpatial_continuousAt ψ H R hR p k (g,y) (hOI hy)
    change Integrable (fun g : H ↦ L (g,y)) ν
    exact compactJointSlice_integrable (V := V) ν L y hL
  let P : E → FormalMultilinearSeries ℝ E E :=
    fun y k ↦ ∫ g : H, iteratedFDeriv ℝ k (F g) y ∂ν
  have hT : HasFTaylorSeriesUpToOn ∞ A P O :=
    integratedSpatialOrders_hasFTaylorSeriesUpToOn ν F O hi hd
  have hC : ContDiffOn ℝ ∞ A O := hT.contDiffOn
  have hU : UniqueDiffOn ℝ O := hO.uniqueDiffOn
  change ∃ s > 0, Metric.ball (e p) s ⊆ I ∧ ContDiffOn ℝ ∞ A (Metric.ball (e p) s) ∧
    ∀ (k : ℕ) (y : E), y ∈ Metric.ball (e p) s → iteratedFDeriv ℝ k A y = P y k
  refine ⟨r,hr,hOI,hC,?_⟩
  intro k y hy
  have hk : (k : WithTop ℕ∞) ≤ ∞ := by
    change ((k : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞)
    exact WithTop.coe_le_coe.mpr le_top
  have hCy : ContDiffAt ℝ k A y := (hC.contDiffAt (hO.mem_nhds hy)).of_le hk
  have hP : P y k = iteratedFDerivWithin ℝ k A O y :=
    hT.eq_iteratedFDerivWithin_of_uniqueDiffOn hk hU hy
  exact (hP.trans (iteratedFDerivWithin_eq_iteratedFDeriv hU hCy hy)).symm

end Actual

end CannasHarness.Smooth.Ch27MomentComponentAveragedChartSmooth
