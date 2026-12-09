import CannasHarness.CodexAIGCChapter24NativeRegularAtlasReducedForm

/-! Genuine common-refinement diagrams and uniqueness from any
covering family of actual slices of the original orbit quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Topology ChartedSpace
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}
  {hμ : IsMomentMap ψ η μ} {ξ : D →L[ℝ] ℝ} {hreg : NativeRegularMomentValue E μ ξ}

local notation "Chart" => NativeRegularDiskChart hμ ξ hreg
local notation "Family" => NativeRegularAtlasSymplecticFamily hμ ξ hreg
local notation:max "K[" c "]" => NativeRegularDiskChart.modelSpace c

/-- Pullback of a chart coefficient field is well-defined over each
certified native refinement map, on its literal disk. -/
def NativeRegularAtlasSymplecticFamily.pullbackRefinement
    (b : Family) {c d : Chart} (e : NativeDiskRefinementEmbedding c.model d.model) :
    c.TwoCoefficients :=
  fun u ↦ Form.pullback (E := K[c]) e.map
    (d.extendTwoCoefficients (b.coefficients d) : Form K[d] K[d] 2) u.val

theorem NativeRegularAtlasSymplecticFamily.pullbackRefinement_eq
    (b : Family) {c d : Chart} (e : NativeDiskRefinementEmbedding c.model d.model) :
    b.pullbackRefinement e = b.coefficients c := by
  funext u
  have hu : u.val ∈ e.map.source := e.source_eq.symm.subset u.property
  refine (b.compatible c d e.map e.map.source
    e.map.open_source e.source_eq.subset e.smooth_map.contDiffOn
    (fun _ hv ↦ e.target_in (e.map.map_source hv))
    (fun v hv ↦ e.orbit_preserving v (e.source_eq.subset hv)) u.val hu).trans ?_
  exact c.extendTwoCoefficients_apply (b.coefficients c) u.val u.property

/-- At every actual quotient overlap, the two pulled-back forms
agree on the genuine common chart, and its smooth embeddings
represent precisely the already-established quotient transition. -/
theorem NativeRegularDiskCommonRefinement.pullbacks_and_transition
    {c d : Chart} {q : nativeLiteralMomentOrbit hμ ξ}
    (R : NativeRegularDiskCommonRefinement c d q) (b : Family) :
    b.pullbackRefinement R.first = b.coefficients R.refined ∧
    b.pullbackRefinement R.second = b.coefficients R.refined ∧
    ∀ s : R.refined.model.modelQuotient,
      ∃ hs : R.first.quotientMap s ∈ nativeChartOverlap c.chart.homeo d.chart.target,
        (c.overlap d ⟨R.first.quotientMap s,hs⟩).val = R.second.quotientMap s :=
  ⟨b.pullbackRefinement_eq R.first,b.pullbackRefinement_eq R.second,R.realizes_transition⟩

/-- A compatible family on the actual regular quotient is determined
by its coefficients on *any* collection of actual charts covering the
original quotient, not just by checking every chart anew. -/
theorem NativeRegularAtlasSymplecticFamily.ext_of_cover
    {a b : Family} (C : Set Chart)
    (hCover : ∀ q : nativeLiteralMomentOrbit hμ ξ, ∃ d ∈ C, q ∈ d.chart.target)
    (he : ∀ d ∈ C, ∀ v : d.model.disk, a.coefficients d v = b.coefficients d v) :
    a = b := by
  apply NativeRegularAtlasSymplecticFamily.ext_disk
  intro c u
  let q := c.chart.homeo (c.model.modelClass u)
  obtain ⟨d,hd,hqd⟩ := hCover q.val
  obtain ⟨v,hv⟩ := d.chart.exists_representative q.val hqd
  have hQ : nativeLiteralMomentClass hμ ξ (c.model.toLevel c.base.property u) =
      nativeLiteralMomentClass hμ ξ (d.model.toLevel d.base.property v) :=
    (c.chart.project u).symm.trans hv.symm
  obtain ⟨g,_,⟨Q⟩⟩ :=
    exists_nativeOverlapLift_of_quotient_eq (hμ := hμ) c.model d.model ξ
      c.base.property d.base.property u v hQ
  let f := nativeOverlapLift c.model d.model g
  have hMove : ∀ x ∈ Q.domain, ∃ r : G, ψ.action r (c.model.param x) = d.model.param (f x) :=
    fun x hx ↦ ⟨d.model.gauge.move (nativeOverlapInput c.model g x) * g,(Q.lifted x hx).symm⟩
  have ha := a.compatible c d f Q.domain Q.open_domain Q.in_source
    Q.smooth_lift.contDiffOn Q.lands_in hMove u.val Q.at_base
  have hb := b.compatible c d f Q.domain Q.open_domain Q.in_source
    Q.smooth_lift.contDiffOn Q.lands_in hMove u.val Q.at_base
  let y : d.model.disk := ⟨f u.val,Q.lands_in Q.at_base⟩
  have hValue : d.extendTwoCoefficients (a.coefficients d) (f u.val) =
      d.extendTwoCoefficients (b.coefficients d) (f u.val) :=
    (d.extendTwoCoefficients_apply (a.coefficients d) y.val y.property).trans
      ((he d hd y).trans (d.extendTwoCoefficients_apply (b.coefficients d) y.val y.property).symm)
  have hPull := nativeModelForm_pullback_congr_value f
    (d.extendTwoCoefficients (a.coefficients d)) (d.extendTwoCoefficients (b.coefficients d)) u.val hValue
  exact (c.extendTwoCoefficients_apply (a.coefficients c) u.val u.property).symm.trans
    (ha.symm.trans (hPull.trans
      (hb.trans (c.extendTwoCoefficients_apply (b.coefficients c) u.val u.property))))

/-- Normalizing by the actual ambient pullback on any covering
subfamily characterizes the same global compatible family uniquely. -/
theorem existsUnique_nativeRegularAtlasReducedForm_on_cover
    (hα : ψ.IsSymplectic η) (C : Set Chart)
    (hCover : ∀ q : nativeLiteralMomentOrbit hμ ξ, ∃ d ∈ C, q ∈ d.chart.target) :
    ∃! b : Family, ∀ c ∈ C, ∀ u : c.model.disk,
      b.coefficients c u = c.inducedTwoCoefficients u := by
  refine ⟨nativeRegularAtlasReducedForm hμ ξ hreg hα,fun _ _ _ ↦ rfl,?_⟩
  intro b hb
  exact NativeRegularAtlasSymplecticFamily.ext_of_cover C hCover hb

/-- Complete atlas-level regular descent: the actual quotient is
covered, each true overlap has a common chart with equal pullbacks,
and the family is uniquely the one with these ambient pullbacks.
No intrinsic orbifold bundle or singular reduction is asserted. -/
theorem nativeRegularAtlasReducedForm_descent (hα : ψ.IsSymplectic η) :
    NativeRegularDiskAtlas hμ ξ hreg ∧
    ∃! b : Family,
      (∀ (c : Chart) (u : c.model.disk), b.coefficients c u = c.inducedTwoCoefficients u) ∧
      ∀ (c d : Chart) (q : nativeLiteralMomentOrbit hμ ξ),
        q ∈ c.chart.target ∩ d.chart.target →
        ∃ R : NativeRegularDiskCommonRefinement c d q,
          b.pullbackRefinement R.first = b.coefficients R.refined ∧
          b.pullbackRefinement R.second = b.coefficients R.refined := by
  let A := nativeRegularDiskAtlas_of_regular hμ ξ hreg
  let b := nativeRegularAtlasReducedForm hμ ξ hreg hα
  refine ⟨A,b,⟨(fun _ _ ↦ rfl),?_⟩,?_⟩
  · intro c d q hq
    obtain ⟨R⟩ := A.common c d q hq
    exact ⟨R,b.pullbackRefinement_eq R.first,b.pullbackRefinement_eq R.second⟩
  · intro d hd
    exact NativeRegularAtlasSymplecticFamily.ext_disk hd.1

end CannasHarness.Smooth.Ch24FiniteSlice
