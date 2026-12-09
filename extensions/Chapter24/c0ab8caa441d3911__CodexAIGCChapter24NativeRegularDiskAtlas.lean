import CannasHarness.CodexAIGCChapter24NativeOrbitChartTransitions
import CannasHarness.CodexAIGCChapter24NativeRegularQuotientTopology

/-! The genuine regular-level quotient is covered by the actual disk
charts, with an actual smooth common refinement at every overlap.
The quotient transition cocycle is derived from the exact chart maps. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section
open scoped Manifold ContDiff Topology
open Set Topology
open CannasHarness.Smooth.Ch23MomentImage
open CannasHarness.Smooth.Ch24FiniteStabilizer

namespace CannasHarness.Smooth.Ch24FiniteSlice

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CommGroup G] [TopologicalSpace G] [ChartedSpace D G]
  [LieGroup 𝓘(ℝ,D) ∞ G] [CompactSpace G]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  {ψ : SmoothAction D G E M} {η : SymplecticForm E M} {μ : M → D →L[ℝ] ℝ}

local notation "F" => (D →L[ℝ] ℝ)

/-- Regularity is the actual moment differential surjectivity at
every point on the literal level; it is not a chart assumption. -/
abbrev NativeRegularMomentValue (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [ChartedSpace E M] (μ : M → F) (ξ : F) : Prop :=
  ∀ x : NativeMomentLevel μ ξ, Function.Surjective (momentLinear (E := E) μ x.val)

/-- One globally eligible chart: the group is the actual stabilizer
of a literal level point and the disk is the actual transverse
kernel's positive averaged sublevel for its derivative action. -/
structure NativeRegularDiskChart (hμ : IsMomentMap ψ η μ) (ξ : F)
    (hreg : NativeRegularMomentValue E μ ξ) where
  base : NativeMomentLevel μ ξ
  P : E →L[ℝ] (orbitLinear ψ base.val).range
  model : NativeSmoothOverlapDisk ψ μ base.val P (momentCutKernel μ base.val P)
  actual_linear : ∀ h, model.linear h = momentCutTangent ψ η μ hμ base.val P model.keepsGauge h
  radiusSq : ℝ
  radius_pos : 0 < radiusSq
  averaged : letI : Finite ↥(ψ.stabilizer base.val) :=
      stabilizer_finite_of_moment_regular ψ η μ hμ base.val (hreg base)
    letI : Fintype ↥(ψ.stabilizer base.val) := Fintype.ofFinite _
    model.disk = {v | finiteAveragedInner model.linear toEuclidean v v < radiusSq}
  chart : NativeDiskQuotientChart model hμ ξ base.property

/-- Every actual point of the regular level admits one of the charts
in the globally eligible family. -/
theorem exists_nativeRegularDiskChart_for (hμ : IsMomentMap ψ η μ) (ξ : F)
    (hreg : NativeRegularMomentValue E μ ξ) (x : NativeMomentLevel μ ξ) :
    ∃ c : NativeRegularDiskChart hμ ξ hreg, c.base = x := by
  obtain ⟨_,P,_,_,S,hA,δ,hδ,hB⟩ :=
    momentRegular_exists_nativeSmoothOverlapDisk ψ η μ hμ x.val (hreg x)
  obtain ⟨c⟩ := exists_nativeDiskQuotientChartRecord S hμ ξ x.property
  exact ⟨⟨x,P,S,hA,δ,hδ,hB,c⟩,rfl⟩

/-- A chart of the family covers each point of the actual quotient.
This also covers the empty-level case without extra assumptions. -/
theorem nativeRegularDiskChart_covers (hμ : IsMomentMap ψ η μ) (ξ : F)
    (hreg : NativeRegularMomentValue E μ ξ) :
    (⋃ c : NativeRegularDiskChart hμ ξ hreg, c.chart.target) = univ := by
  apply eq_univ_of_forall
  intro q
  let x : NativeMomentLevel μ ξ := Quotient.out q
  have hx : nativeLiteralMomentClass hμ ξ x = q := Quotient.out_eq q
  obtain ⟨c,hc⟩ := exists_nativeRegularDiskChart_for hμ ξ hreg x
  have hp : nativeLiteralMomentClass hμ ξ c.base = q :=
    (congrArg (nativeLiteralMomentClass hμ ξ) hc).trans hx
  exact mem_iUnion.mpr ⟨c,hp ▸ c.chart.contains_center⟩

/-- A common refinement is a member of that same family, with actual
smooth embeddings on the whole model disk and literal quotient
projection identities over both charts. -/
structure NativeRegularDiskCommonRefinement
    {hμ : IsMomentMap ψ η μ} {ξ : F} {hreg : NativeRegularMomentValue E μ ξ}
    (c₁ c₂ : NativeRegularDiskChart hμ ξ hreg) (q : nativeLiteralMomentOrbit hμ ξ) where
  refined : NativeRegularDiskChart hμ ξ hreg
  at_overlap : q ∈ refined.chart.target
  subchart : refined.chart.target ⊆ c₁.chart.target ∩ c₂.chart.target
  first : NativeDiskRefinementEmbedding refined.model c₁.model
  second : NativeDiskRefinementEmbedding refined.model c₂.model
  quotient_open_first : IsOpenEmbedding first.quotientMap
  quotient_open_second : IsOpenEmbedding second.quotientMap
  project_first : ∀ s : refined.model.modelQuotient,
    (c₁.chart.homeo (first.quotientMap s)).val = (refined.chart.homeo s).val
  project_second : ∀ s : refined.model.modelQuotient,
    (c₂.chart.homeo (second.quotientMap s)).val = (refined.chart.homeo s).val

/-- Every point of every true overlap has a common refinement in the
same global chart family. The representatives are chosen from the
actual given chart images, not additional supplied atlas data. -/
theorem exists_nativeRegularDiskCommonRefinement
    {hμ : IsMomentMap ψ η μ} {ξ : F} {hreg : NativeRegularMomentValue E μ ξ}
    (c₁ c₂ : NativeRegularDiskChart hμ ξ hreg) (q : nativeLiteralMomentOrbit hμ ξ)
    (hq : q ∈ c₁.chart.target ∩ c₂.chart.target) :
    Nonempty (NativeRegularDiskCommonRefinement c₁ c₂ q) := by
  obtain ⟨u,hu⟩ := c₁.chart.exists_representative q hq.1
  obtain ⟨v,hv⟩ := c₂.chart.exists_representative q hq.2
  let z := c₁.model.toLevel c₁.base.property u
  have hz : Function.Surjective (momentLinear (E := E) μ (c₁.model.param u.val)) := hreg z
  obtain ⟨_,_,P,S,hA,δ,hδ,hB,e₁,e₂,_,_,_,_,c,hSub,hAt,hE₁,hE₂,hp⟩ :=
    exists_nativeCommonDiskRefinement_at_overlap c₁.model c₂.model hμ ξ
      c₁.base.property c₂.base.property c₁.chart c₂.chart u v (hu.trans hv.symm) hz
  let c₀ : NativeRegularDiskChart hμ ξ hreg := ⟨z,P,S,hA,δ,hδ,hB,c⟩
  exact ⟨⟨c₀,hu ▸ hAt,hSub,e₁,e₂,hE₁,hE₂,(fun s ↦ (hp s).1),(fun s ↦ (hp s).2)⟩⟩

/-- Global coverage and smooth common refinement on the literal
Hausdorff orbit quotient, certified for the family of actual charts.
No choice of upstairs triple lifts or effective-action convention
is built into this record. -/
structure NativeRegularDiskAtlas (hμ : IsMomentMap ψ η μ) (ξ : F)
    (hreg : NativeRegularMomentValue E μ ξ) : Prop where
  hausdorff : T2Space (nativeLiteralMomentOrbit hμ ξ)
  covers : (⋃ c : NativeRegularDiskChart hμ ξ hreg, c.chart.target) = univ
  common : ∀ (c₁ c₂ : NativeRegularDiskChart hμ ξ hreg) (q : nativeLiteralMomentOrbit hμ ξ),
    q ∈ c₁.chart.target ∩ c₂.chart.target → Nonempty (NativeRegularDiskCommonRefinement c₁ c₂ q)

/-- The actual global atlas certificate is built entirely from
regularity and the native constructions, not supplied transition laws. -/
theorem nativeRegularDiskAtlas_of_regular (hμ : IsMomentMap ψ η μ) (ξ : F)
    (hreg : NativeRegularMomentValue E μ ξ) : NativeRegularDiskAtlas hμ ξ hreg :=
  ⟨nativeLiteralMomentOrbit_t2 hμ ξ,nativeRegularDiskChart_covers hμ ξ hreg,
    exists_nativeRegularDiskCommonRefinement⟩

/-- The global family's actual quotient transition is a homeomorphism
of the two true open overlap subspaces. -/
def NativeRegularDiskChart.overlap
    {hμ : IsMomentMap ψ η μ} {ξ : F} {hreg : NativeRegularMomentValue E μ ξ}
    (c₀ c₁ : NativeRegularDiskChart hμ ξ hreg) :
    nativeChartOverlap c₀.chart.homeo c₁.chart.target ≃ₜ
      nativeChartOverlap c₁.chart.homeo c₀.chart.target :=
  nativeChartOverlapHomeomorph c₀.chart.homeo c₁.chart.homeo

/-- The smooth common refinement realizes the actual transition:
its first quotient embedding, followed by the actual overlap map,
is exactly its second quotient embedding. -/
theorem NativeRegularDiskCommonRefinement.realizes_transition
    {hμ : IsMomentMap ψ η μ} {ξ : F} {hreg : NativeRegularMomentValue E μ ξ}
    {c₁ c₂ : NativeRegularDiskChart hμ ξ hreg} {q : nativeLiteralMomentOrbit hμ ξ}
    (R : NativeRegularDiskCommonRefinement c₁ c₂ q) (s : R.refined.model.modelQuotient) :
    ∃ hs : R.first.quotientMap s ∈ nativeChartOverlap c₁.chart.homeo c₂.chart.target,
      (c₁.overlap c₂ ⟨R.first.quotientMap s,hs⟩).val = R.second.quotientMap s := by
  have H : (c₁.chart.homeo (R.first.quotientMap s)).val =
      (c₂.chart.homeo (R.second.quotientMap s)).val :=
    (R.project_first s).trans (R.project_second s).symm
  have hs : R.first.quotientMap s ∈ nativeChartOverlap c₁.chart.homeo c₂.chart.target := by
    change (c₁.chart.homeo (R.first.quotientMap s)).val ∈ c₂.chart.target
    rw [H]
    exact (c₂.chart.homeo (R.second.quotientMap s)).property
  refine ⟨hs,?_⟩
  apply c₂.chart.homeo.injective
  apply Subtype.ext
  exact (nativeChartTransitionAt_project c₁.chart.homeo c₂.chart.homeo
    (R.first.quotientMap s) hs).trans H

/-- The actual chart maps of the global family satisfy the quotient
triple-overlap cocycle. This is a literal composition identity, not
an assumed choice of compatible smooth lifts upstairs. -/
theorem NativeRegularDiskChart.overlap_cocycle
    {hμ : IsMomentMap ψ η μ} {ξ : F} {hreg : NativeRegularMomentValue E μ ξ}
    (c₀ c₁ c₂ : NativeRegularDiskChart hμ ξ hreg)
    (q : c₀.model.modelQuotient)
    (h₁ : q ∈ nativeChartOverlap c₀.chart.homeo c₁.chart.target)
    (h₂ : q ∈ nativeChartOverlap c₀.chart.homeo c₂.chart.target) :
    ∃ h₁₂ : (c₀.overlap c₁ ⟨q,h₁⟩).val ∈ nativeChartOverlap c₁.chart.homeo c₂.chart.target,
      (c₁.overlap c₂ ⟨(c₀.overlap c₁ ⟨q,h₁⟩).val,h₁₂⟩).val =
        (c₀.overlap c₂ ⟨q,h₂⟩).val :=
  nativeChartTransitionAt_cocycle c₀.chart.homeo c₁.chart.homeo c₂.chart.homeo q h₁ h₂

end CannasHarness.Smooth.Ch24FiniteSlice
