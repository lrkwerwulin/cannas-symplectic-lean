import CannasHarness.CodexAIGCChapter27MomentComponentWeightedSpatialOrders

/-! Cannas da Silva, January 2006, Homework 21(2–3), pp.174–175,
PDF182:b004 and PDF183:b001–b002. Differentiation of each spatial order
of the actual coordinate integrand under normalized Haar on one open
ball. This is the successor step before identifying the iterated
derivatives of the average itself. -/

set_option autoImplicit false
set_option warningAsError true
noncomputable section

open Set Filter ChartedSpace TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology MeasureTheory

namespace CannasHarness.Smooth.Ch27MomentComponentAveragedSpatialStep

open Ch27TorusNativeOneParameter Ch27PeriodOneTorusLieGroup
open Ch27MomentComponentTangentRepresentation Ch27MomentComponentClosedTangentKernel
open Ch27MomentComponentInvariantChartNeighborhood Ch27MomentComponentWeightedChartHaar
open Ch27MomentComponentWeightedChartSpatialBound Ch27MomentComponentAveragedChartEquivariance
open Ch27MomentComponentWeightedSpatialOrders

section Parametric

variable {P E F : Type*} [TopologicalSpace P] [T2Space P] [CompactSpace P]
  [MeasurableSpace P] [BorelSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
private theorem compactParametricSlice_integrable (ν : Measure P) [IsFiniteMeasure ν]
    {U : Set E} {G : E → P → F} (hG : ∀ (g : P) (y : E), y ∈ U →
      ContinuousAt (fun b : P × E ↦ G b.2 b.1) (g,y)) (y : E) (hy : y ∈ U) :
    Integrable (G y) ν := by
  have hι : Continuous (fun g : P ↦ (g,y)) := continuous_id.prodMk continuous_const
  have hc : Continuous (G y) := by
    apply continuous_iff_continuousAt.mpr
    intro g
    have hg : ContinuousAt (fun a : P ↦ (a,y)) g := hι.continuousAt
    exact (hG g y hy).comp_of_eq hg rfl
  exact integrableOn_univ.mp
    (hc.continuousOn.integrableOn_compact (μ := ν) isCompact_univ)

/-- A genuine compact-family differentiation step on a common open
spatial region; measurability and integrability follow from compact
continuous slices, while the derivative bound is supplied uniformly. -/
theorem compactParametricIntegral_hasFDerivAt (ν : Measure P) [IsFiniteMeasure ν]
    {U : Set E} (hU : IsOpen U) {G : E → P → F} {D : E → P → E →L[ℝ] F}
    (hG : ∀ (g : P) (y : E), y ∈ U →
      ContinuousAt (fun b : P × E ↦ G b.2 b.1) (g,y))
    (hD : ∀ (g : P) (y : E), y ∈ U →
      ContinuousAt (fun b : P × E ↦ D b.2 b.1) (g,y))
    (K : ℝ) (hK : ∀ (g : P) (y : E), y ∈ U → ‖D y g‖ ≤ K)
    (hdiff : ∀ (g : P) (y : E), y ∈ U → HasFDerivAt (G · g) (D y g) y)
    (y : E) (hy : y ∈ U) :
    HasFDerivAt (fun z ↦ ∫ g, G z g ∂ν) (∫ g, D y g ∂ν) y := by
  have hns : U ∈ 𝓝 y := hU.mem_nhds hy
  have hGae : ∀ᶠ v in 𝓝 y, AEStronglyMeasurable (G v) ν := by
    filter_upwards [hns] with v hv
    exact (compactParametricSlice_integrable ν hG v hv).aestronglyMeasurable
  have hDy : AEStronglyMeasurable (D y) ν :=
    (compactParametricSlice_integrable ν hD y hy).aestronglyMeasurable
  have hKi : Integrable (fun _ : P ↦ K) ν := integrable_const K
  have hbound : ∀ᵐ g ∂ν, ∀ v ∈ U, ‖D v g‖ ≤ K := Eventually.of_forall hK
  have hdiffae : ∀ᵐ g ∂ν, ∀ v ∈ U, HasFDerivAt (G · g) (D v g) v :=
    Eventually.of_forall hdiff
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le hns hGae
    (compactParametricSlice_integrable ν hG y hy) hDy hbound hKi hdiffae

end Parametric

section Slice

variable {D G E M : Type*} [Group G] [NormedAddCommGroup D] [NormedSpace ℝ D]
  [TopologicalSpace G] [ChartedSpace D G] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- At a fixed actual subgroup parameter, the original integrand slice
is smooth wherever the literal original action stays in the chart. -/
theorem weightedChartSlice_contDiffAt (ψ : SmoothAction D G E M) (H : Subgroup G)
    (R : H →* (E ≃L[ℝ] E)) (p : M) (g : H) (y : E)
    (hy : y ∈ (chartAt E p) '' subgroupActionCore ψ H (chartAt E p).source) :
    ContDiffAt ℝ ∞ (weightedChartInCoordinates ψ H R p g) y := by
  let e := chartAt E p
  let A : E → M := fun v ↦ ψ.action (g : G) (e.symm v)
  obtain ⟨q,hq,hqy⟩ := hy
  have hqs : q ∈ e.source := subgroupActionCore_subset ψ H e.source hq
  have hyt : y ∈ e.target := hqy ▸ e.map_source hqs
  have hread : e.symm y = q := by rw [← hqy,e.left_inv hqs]
  have hA : A y ∈ e.source := by
    change ψ.action (g : G) (e.symm y) ∈ e.source
    rw [hread]
    exact hq g
  have hcs : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm e.target := contMDiffOn_chart_symm
  have hQ : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e.symm y :=
    (hcs y hyt).contMDiffAt (e.open_target.mem_nhds hyt)
  have hg : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,D) ∞ (fun _ : E ↦ (g : G)) y := contMDiffAt_const
  have hAx : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ A y :=
    ψ.smooth.contMDiffAt.comp y (hg.prodMk hQ)
  have hc : ContMDiffOn 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e e.source := contMDiffOn_chart
  have hh : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (e ∘ A) y :=
    ((hc (A y) hA).contMDiffAt (e.open_source.mem_nhds hA)).comp y hAx
  let L : E →L[ℝ] E := chartCoordinateTangent p (show E →L[ℝ] E from R g⁻¹)
  have hL : ContDiff ℝ ∞ (L : E → E) :=
    ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := E) (F := E) (n := ∞) L
  exact hL.contDiffAt.comp y (hh.contDiffAt.sub contDiffAt_const)

end Slice

section Actual

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]

/-- For every order on one actual open ball, the derivative of the
Haar integral of that weighted spatial order is the Haar integral
of its genuine Fréchet derivative. This is not yet a smoothness
theorem for the averaged chart nor a fixed-submanifold statement. -/
theorem actualMomentAveragedSpatialOrder_hasFDerivAt (n : ℕ) :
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
      letI : MeasurableSpace H := borel H
      let ν := normalizedTorusSubgroupHaar X
      ∃ r > 0, Metric.ball (e p) r ⊆ e '' subgroupActionCore ψ H e.source ∧
        ∀ (k : ℕ) (y : E), y ∈ Metric.ball (e p) r →
          HasFDerivAt (fun v ↦ ∫ g : H, iteratedFDeriv ℝ k (F g) v ∂ν)
            (∫ g : H, fderiv ℝ (iteratedFDeriv ℝ k (F g)) y ∂ν) y := by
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
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  let ν : Measure H := normalizedTorusSubgroupHaar X
  letI : IsProbabilityMeasure ν := (normalizedTorusSubgroupHaar_probability X).1
  let e := chartAt E p
  let R := criticalTorusTangentRepresentation n ψ w μ hm X p hp
  let F : H → E → E := weightedChartInCoordinates ψ H R p
  let I : Set E := e '' subgroupActionCore ψ H e.source
  obtain ⟨r,hr,hball,hB⟩ := actualMomentWeightedChart_allOrders_uniformBound n ψ w μ hm X p hp
  let O : Set E := Metric.ball (e p) r
  have hO : IsOpen O := Metric.isOpen_ball
  have hsub : O ⊆ Metric.closedBall (e p) r := Metric.ball_subset_closedBall
  have hOI : O ⊆ I := hsub.trans hball
  have hR : Continuous (fun g : H ↦ (show E →L[ℝ] E from R g)) :=
    criticalTorusTangentRepresentation_coe_continuous n ψ w μ hm X p hp
  change ∃ s > 0, Metric.ball (e p) s ⊆ I ∧
    ∀ (k : ℕ) (y : E), y ∈ Metric.ball (e p) s →
      HasFDerivAt (fun v ↦ ∫ g : H, iteratedFDeriv ℝ k (F g) v ∂ν)
        (∫ g : H, fderiv ℝ (iteratedFDeriv ℝ k (F g)) y ∂ν) y
  refine ⟨r,hr,hOI,?_⟩
  intro k y hy
  let T := (E [×k]→L[ℝ] E)
  let V := (E [×(k+1)]→L[ℝ] E)
  let L : V → (E →L[ℝ] T) :=
    continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ E) E
  let Q : E → H → T := fun v g ↦ iteratedFDeriv ℝ k (F g) v
  let D : E → H → E →L[ℝ] T := fun v g ↦ fderiv ℝ (iteratedFDeriv ℝ k (F g)) v
  have hQ (g : H) (v : E) (hv : v ∈ O) :
      ContinuousAt (fun b : H × E ↦ Q b.2 b.1) (g,v) :=
    weightedChartIteratedSpatial_continuousAt ψ H R hR p k (g,v) (hOI hv)
  have hL : Continuous L :=
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k+1) ↦ E) E).continuous
  have hD (g : H) (v : E) (hv : v ∈ O) :
      ContinuousAt (fun b : H × E ↦ D b.2 b.1) (g,v) := by
    let Q₁ : H × E → V := fun b ↦ iteratedFDeriv ℝ (k+1) (F b.1) b.2
    have hQ₁ : ContinuousAt Q₁ (g,v) :=
      weightedChartIteratedSpatial_continuousAt ψ H R hR p (k+1) (g,v) (hOI hv)
    have hLv : ContinuousAt L (Q₁ (g,v)) := hL.continuousAt
    have hEq : (fun b : H × E ↦ D b.2 b.1) = L ∘ Q₁ := by
      funext b
      exact congrFun (fderiv_iteratedFDeriv (𝕜 := ℝ) (n := k) (f := F b.1)) b.2
    rw [hEq]
    exact hLv.comp hQ₁
  obtain ⟨K,hK⟩ := hB (k+1)
  have hDn (g : H) (v : E) (hv : v ∈ O) : ‖D v g‖ ≤ K := by
    change ‖fderiv ℝ (iteratedFDeriv ℝ k (F g)) v‖ ≤ K
    rw [norm_fderiv_iteratedFDeriv]
    exact hK g v (hsub hv)
  have hDd (g : H) (v : E) (hv : v ∈ O) : HasFDerivAt (Q · g) (D v g) v := by
    have hc : ContDiffAt ℝ ∞ (F g) v := weightedChartSlice_contDiffAt ψ H R p g v (hOI hv)
    have hk : (k : WithTop ℕ∞) < ∞ := by
      change ((k : ℕ∞) : WithTop ℕ∞) < ((⊤ : ℕ∞) : WithTop ℕ∞)
      exact WithTop.coe_lt_coe.mpr (ENat.coe_lt_top k)
    exact (hc.differentiableAt_iteratedFDeriv (m := k) hk).hasFDerivAt
  exact compactParametricIntegral_hasFDerivAt ν hO hQ hD K hDn hDd y hy

end Actual

end CannasHarness.Smooth.Ch27MomentComponentAveragedSpatialStep
