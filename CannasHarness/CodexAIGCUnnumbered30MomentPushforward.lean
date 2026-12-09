import CannasHarness.CodexAIGCUnnumbered30ChartMeasure
import CannasHarness.CodexAIGCUnnumbered30MomentBoundary
import Mathlib.Analysis.Convex.Measure

/-! A conditional global pushforward, ready to apply to the genuine glued volume. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology
namespace CannasHarness.Delzant
variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}

/-- In fact any point over the interior lies in every actual vertex patch:
if an omitted coordinate vanished, its facet equation would be active. -/
theorem ch30InteriorMoment_mem_vertexPatch
    (hF : IsFacetPresentation v bounds) (hs : Function.Surjective (ch28RealProjection v))
    (c : Ch29VertexChartData v bounds) (q : ch29KernelOrbitQuotient v bounds)
    (hq : ch29OrbitQuotientMoment v bounds hs q ∈ interior (halfspacePolytope v bounds)) :
    q ∈ ch29VertexQuotientPatch v bounds c.face := by
  induction q using Quotient.inductionOn with
  | h z =>
    refine ⟨z, ?_, rfl⟩
    intro j _
    have hp : ch29MomentRepresentative v bounds z ∈ interior (halfspacePolytope v bounds) := hq
    have hm := ch29MomentRepresentative_spec v bounds z
    intro hj
    have he := (ch29Active_iff_zero_of_moment v bounds _ z.1 hm.symm j).mpr hj
    exact ch30ActiveRow_not_mem_interior _ j (ch30FacetNormal_ne_zero hF j) he hp

/-- The complement of the chart's moment window in the polytope is
contained in its Lebesgue-null frontier. -/
theorem ch30VertexMomentDomain_restrict_eq
    (hD : IsPolytope (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (face : Fin n ↪ Fin d) :
    (volume : Measure (Fin n → ℝ)).restrict (ch30VertexMomentDomain v bounds face) =
      volume.restrict (halfspacePolytope v bounds) := by
  let Δ := halfspacePolytope v bounds
  let P := ch30VertexMomentDomain v bounds face
  have hConv : Convex ℝ Δ := by
    obtain ⟨s, -, hs⟩ := hD
    change Convex ℝ (halfspacePolytope v bounds)
    rw [hs]
    exact convex_convexHull _ _
  have hNull : (volume : Measure (Fin n → ℝ)) (frontier Δ) = 0 :=
    hConv.addHaar_frontier volume
  have hSub : Δ \ P ⊆ frontier Δ := by
    rintro x ⟨hx,hp⟩
    apply (ch30MomentPolytope_frontier_iff hF x hx).2
    by_contra! he
    exact hp ⟨hx, fun j _ ↦ lt_of_le_of_ne (hx j) (he j)⟩
  apply Measure.restrict_congr_set
  filter_upwards [compl_mem_ae_iff.mpr (measure_mono_null hSub hNull)] with x hx
  apply propext
  show x ∈ P ↔ x ∈ Δ
  exact ⟨fun h ↦ h.1, fun h ↦ by
    by_contra hn
    exact hx ⟨h,hn⟩⟩

/-- For a Borel measure on the actual orbit quotient, agreement with
one full vertex chart and vanishing on the frontier preimage imply
the exact period-one pushforward to Lebesgue restricted to Δ. -/
theorem ch30Moment_map_of_chartAgreement
    [MeasurableSpace (ch29KernelOrbitQuotient v bounds)]
    [BorelSpace (ch29KernelOrbitQuotient v bounds)]
    (hD : IsPolytope (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v)) (c : Ch29VertexChartData v bounds)
    (m : Measure (ch29KernelOrbitQuotient v bounds))
    (hmμ : Measurable (ch29OrbitQuotientMoment v bounds hs))
    (hChart : m.restrict (ch29VertexPartialHomeomorph c).source =
      Measure.map (ch29VertexPartialHomeomorph c).symm
        ((volume : Measure (Fin n → ℂ)).restrict (ch29VertexPartialHomeomorph c).target))
    (hBoundary : m (ch29OrbitQuotientMoment v bounds hs ⁻¹' frontier (halfspacePolytope v bounds)) = 0) :
    Measure.map (ch29OrbitQuotientMoment v bounds hs) m =
      (volume : Measure (Fin n → ℝ)).restrict (halfspacePolytope v bounds) := by
  let μ := ch29OrbitQuotientMoment v bounds hs
  let Δ := halfspacePolytope v bounds
  let C := ch29VertexPartialHomeomorph c
  have hΔ (x : ch29KernelOrbitQuotient v bounds) : μ x ∈ Δ := by
    change ch29OrbitQuotientMoment v bounds hs x ∈ halfspacePolytope v bounds
    rw [← ch29OrbitQuotientMoment_range v bounds hs]
    exact mem_range_self x
  have hSrc : m.restrict C.source = m := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply mem_ae_iff.mpr
    apply measure_mono_null _ hBoundary
    intro q hq
    refine ⟨subset_closure (hΔ q), ?_⟩
    intro hI
    apply hq
    change q ∈ (ch29VertexPartialHomeomorph c).source
    rw [ch29VertexPartialHomeomorph_source]
    exact ch30InteriorMoment_mem_vertexPatch hF hs c q hI
  let ν := (volume : Measure (Fin n → ℂ)).restrict C.target
  have hMeas : AEMeasurable C.symm ν :=
    C.continuousOn_invFun.aemeasurable C.open_target.measurableSet
  have hEq : μ ∘ C.symm =ᵐ[ν] ch29SliceMomentPoint v bounds c.face c.basis c.basis_spec := by
    filter_upwards [ae_restrict_mem C.open_target.measurableSet] with w hw
    have hw' := hw
    change w ∈ (ch29VertexPartialHomeomorph c).target at hw'
    rw [ch29VertexPartialHomeomorph_target] at hw'
    change μ ((ch29VertexPartialHomeomorph c).symm w) = _
    rw [ch29VertexPartialHomeomorph_symm_apply c w hw', ch29VertexQuotientHomeomorph_symm_apply]
    exact ch30SliceMomentPoint_eq_quotientMoment v bounds c.face c.basis c.basis_spec hs w hw'
  calc
    Measure.map μ m = Measure.map μ (m.restrict C.source) := by rw [hSrc]
    _ = Measure.map μ (Measure.map C.symm ν) := by rw [hChart]
    _ = Measure.map (μ ∘ C.symm) ν :=
      AEMeasurable.map_map_of_aemeasurable hmμ.aemeasurable hMeas
    _ = Measure.map (ch29SliceMomentPoint v bounds c.face c.basis c.basis_spec) ν :=
      Measure.map_congr hEq
    _ = _ := by
      change Measure.map _ ((volume : Measure (Fin n → ℂ)).restrict
        (ch29VertexPartialHomeomorph c).target) = _
      rw [ch29VertexPartialHomeomorph_target, ch30SliceMomentPoint_map_chart_volume,
        ch30VertexMomentDomain_restrict_eq hD hF]

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch30InteriorMoment_mem_vertexPatch
#print axioms CannasHarness.Delzant.ch30VertexMomentDomain_restrict_eq
#print axioms CannasHarness.Delzant.ch30Moment_map_of_chartAgreement
