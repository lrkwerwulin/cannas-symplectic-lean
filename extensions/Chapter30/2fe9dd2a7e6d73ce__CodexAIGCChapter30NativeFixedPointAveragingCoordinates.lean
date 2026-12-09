import CannasHarness.CodexAIGCChapter30NativeFixedPointHaarAverage

/-! The averaging integrand is genuinely jointly continuous for the
literal centered manifold chart on the constructed invariant core.
Each sample has the identity derivative at the center; interchange of
differentiation with Haar integration is kept separate. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option maxSynthPendingDepth 7

noncomputable section
open scoped Manifold ContDiff Topology
open Metric Set Filter MeasureTheory Module
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actualFixedPointHaarIntegrand_continuous_of_phi (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) {U : TopologicalSpace.Opens M} (hU : StableOpen a U)
    {φ : U → E} (hφ : Continuous φ) :
    Continuous (fun z : Circle × U => actualFixedPointHaarIntegrand a p hU φ z.1 z.2) :=
  (fixedPoint_tangent_apply_continuous a hp).comp
    ((continuous_inv.comp continuous_fst).prodMk
      (hφ.comp (onStableOpen a U hU).smooth.continuous))

def fixedPointBaseChartOpen (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] (p : M) : TopologicalSpace.Opens M :=
  ⟨(chartAt E p).source,(chartAt E p).open_source⟩

abbrev fixedPointAveragingDomain (a : NativeCircleAction E M) (p : M) : TopologicalSpace.Opens M :=
  circleInvariantCore a (fixedPointBaseChartOpen E p)

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem fixedPointAveragingDomain_stable (a : NativeCircleAction E M) (p : M) :
    StableOpen a (fixedPointAveragingDomain a p) :=
  circleInvariantCore_stable a _

def fixedPointAveragingCenter (a : NativeCircleAction E M) {p : M} (hp : p ∈ a.fixedLocus) :
    fixedPointAveragingDomain a p :=
  ⟨p,circleInvariantCore_contains_fixed a _ hp (mem_chart_source E p)⟩

/-- The original manifold chart, normalized to take value zero at its
center, restricted to the actual invariant open core. -/
def fixedPointRawCenteredCoordinates (a : NativeCircleAction E M) (p : M)
    (x : fixedPointAveragingDomain a p) : E :=
  chartAt E p x.val - chartAt E p p

theorem fixedPointRawCenteredCoordinates_smooth (a : NativeCircleAction E M) (p : M) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (fixedPointRawCenteredCoordinates a p) := by
  let U := fixedPointAveragingDomain a p
  let i : U → M := Subtype.val
  let e := chartAt E p
  have hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i := contMDiff_subtype_val
  have hE : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ (e ∘ i) := by
    intro x
    have hx : x.val ∈ e.source := circleInvariantCore_subset a (fixedPointBaseChartOpen E p) x.property
    have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e (i x) :=
      contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hx
    exact he.comp x (hi x)
  exact hE.sub contMDiff_const

omit [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem fixedPointRawCenteredCoordinates_zero (a : NativeCircleAction E M) {p : M} (hp : p ∈ a.fixedLocus) :
    fixedPointRawCenteredCoordinates a p (fixedPointAveragingCenter a hp) = 0 :=
  sub_self _

/-- In the real manifold tangent coordinate at the center, the raw
centered chart has the identity derivative. -/
theorem fixedPointRawCenteredCoordinates_mfderiv (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fixedPointRawCenteredCoordinates a p) (fixedPointAveragingCenter a hp) :
      E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  let U := fixedPointAveragingDomain a p
  let i : U → M := Subtype.val
  let e := chartAt E p
  let x := fixedPointAveragingCenter a hp
  have hi : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ i := contMDiff_subtype_val
  have hsource : p ∈ e.source := mem_chart_source E p
  have he : ContMDiffAt 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ e (i x) :=
    contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas p) hsource
  have H := mfderiv_comp x (he.mdifferentiableAt (by simp)) ((hi x).mdifferentiableAt (by simp))
  rw [nativeOpenInclusion_mfderiv] at H
  let D : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) e p
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e ∘ i) x : E →L[ℝ] E) = D.comp (ContinuousLinearMap.id ℝ E) at H
  rw [comp_id] at H
  have hId : D = ContinuousLinearMap.id ℝ E := by
    unfold D
    rw [mfderiv_chartAt_eq_tangentCoordChange hsource]
    apply ContinuousLinearMap.ext
    intro v
    exact tangentCoordChange_self (show p ∈ (extChartAt 𝓘(ℝ,E) p).source by rwa [extChartAt_source])
  have hEi := (he.comp x (hi x)).mdifferentiableAt (by simp)
  have hc : MDifferentiableAt 𝓘(ℝ,E) 𝓘(ℝ,E) (fun _ : U => e p) x := mdifferentiableAt_const
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun z => (e ∘ i) z - e p) x : E →L[ℝ] E) = _
  have heq := mfderiv_sub hEi hc
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun z => (e ∘ i) z - e p) x : E →L[ℝ] E) =
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (e ∘ i) x) -
      (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (fun _ : U => e p) x) at heq
  rw [heq,H,hId,mfderiv_const]
  change ContinuousLinearMap.id ℝ E - (0 : E →L[ℝ] E) = _
  exact sub_zero _

/-- Each true Haar summand has differential the identity at the
center, before any interchange of differentiation and integration. -/
theorem fixedPointActualHaarSummand_mfderiv (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) (g : Circle) :
    (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E)
      (actualFixedPointHaarIntegrand a p (fixedPointAveragingDomain_stable a p)
        (fixedPointRawCenteredCoordinates a p) g) (fixedPointAveragingCenter a hp) :
      E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  let U := fixedPointAveragingDomain a p
  let x := fixedPointAveragingCenter a hp
  let S := fixedPointAveragingDomain_stable a p
  let b := onStableOpen a U S
  let φ := fixedPointRawCenteredCoordinates a p
  let L := a.translateD g⁻¹ p
  let R := a.translateD g p
  have hx : b.act g x = x := Subtype.ext (hp g)
  have hφ := fixedPointRawCenteredCoordinates_smooth a p
  have hb := b.translate_smooth g
  have H := mfderiv_comp x ((hφ (b.act g x)).mdifferentiableAt (by simp))
    ((hb x).mdifferentiableAt (by simp))
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (φ ∘ b.act g) x : E →L[ℝ] E) =
    (show E →L[ℝ] E from mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) φ (b.act g x)).comp (b.translateD g x) at H
  have hQ : (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (φ ∘ b.act g) x : E →L[ℝ] E) = R := by
    rw [H,hx,fixedPointRawCenteredCoordinates_mfderiv a hp,onStableOpen_translateD]
    rfl
  have hL : ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,E) ∞ L := L.contDiff.contMDiff
  have HG := mfderiv_comp x ((hL (φ (b.act g x))).mdifferentiableAt (by simp))
    (((hφ.comp hb) x).mdifferentiableAt (by simp))
  let K : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) L (φ (b.act g x))
  have hK : K = L := by
    unfold K
    rw [mfderiv_eq_fderiv]
    exact L.fderiv
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (L ∘ φ ∘ b.act g) x : E →L[ℝ] E) =
    K.comp (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (φ ∘ b.act g) x) at HG
  change (mfderiv 𝓘(ℝ,E) 𝓘(ℝ,E) (L ∘ φ ∘ b.act g) x : E →L[ℝ] E) = _
  exact HG.trans ((congrArg₂ ContinuousLinearMap.comp hK hQ).trans (fixedPoint_tangent_inverse a hp g).1)

/-- The literal Haar-averaged chart candidate on the constructed
invariant neighborhood, with no hypothesized joint continuity. -/
def fixedPointActualAveragedCoordinates (a : NativeCircleAction E M) (p : M)
    (x : fixedPointAveragingDomain a p) : E :=
  actualFixedPointHaarAverage a p (fixedPointAveragingDomain_stable a p) (fixedPointRawCenteredCoordinates a p) x

variable [CompleteSpace E]

theorem fixedPointActualAveragedCoordinates_equivariant (a : NativeCircleAction E M)
    {p : M} (hp : p ∈ a.fixedLocus) (g : Circle) (x : fixedPointAveragingDomain a p) :
    fixedPointActualAveragedCoordinates a p
      ((onStableOpen a _ (fixedPointAveragingDomain_stable a p)).act g x) =
      a.translateD g p (fixedPointActualAveragedCoordinates a p x) :=
  actualFixedPointHaarAverage_equivariant a p _ _ hp
    (actualFixedPointHaarIntegrand_continuous_of_phi a hp _ (fixedPointRawCenteredCoordinates_smooth a p).continuous) g x

omit [CompleteSpace E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem fixedPointActualAveragedCoordinates_zero (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) :
    fixedPointActualAveragedCoordinates a p (fixedPointAveragingCenter a hp) = 0 :=
  actualFixedPointHaarAverage_fixed a p _ _ hp _ (fixedPointRawCenteredCoordinates_zero a hp)

omit [CompleteSpace E] in
theorem fixedPointActualAveragedCoordinates_continuous (a : NativeCircleAction E M) {p : M}
    (hp : p ∈ a.fixedLocus) [FirstCountableTopology (fixedPointAveragingDomain a p)]
    [LocallyCompactSpace (fixedPointAveragingDomain a p)] :
    Continuous (fixedPointActualAveragedCoordinates a p) :=
  actualFixedPointHaarAverage_continuous a p _ _
    (actualFixedPointHaarIntegrand_continuous_of_phi a hp _
      (fixedPointRawCenteredCoordinates_smooth a p).continuous)

end CannasHarness.Smooth.NativeCartanExcision
