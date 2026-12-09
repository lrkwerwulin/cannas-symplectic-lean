import CannasHarness.CodexAIGCUnnumbered30MomentPushforward
import CannasHarness.CodexAIGCUnnumbered30AtlasVolume
import CannasHarness.CodexAIGCUnnumbered30PeriodNormalization
import CannasHarness.CodexAIGCUnnumbered29GlobalHamiltonianBridge

/-! Global period-one and radian pushforwards for the actual atlas Borel
measure, uniquely characterized by standard coordinate Lebesgue. -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Topology
open scoped ENNReal
namespace CannasHarness.Delzant
variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local notation "Q" => ch29KernelOrbitQuotient v bounds
local instance : MeasurableSpace (ch29KernelOrbitQuotient v bounds) := borel _
local instance : BorelSpace (ch29KernelOrbitQuotient v bounds) := ⟨rfl⟩

private theorem ch30Moment_measurable
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v)) :
    Measurable (ch29OrbitQuotientMoment v bounds hs) := by
  letI := ch29VertexChartedSpace hD hF
  exact (ch29OrbitQuotientMoment_contMDiff hD hF hs).continuous.measurable

theorem ch30AtlasVolume_momentBoundary_null
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v)) :
    ch30AtlasVolume hD hF (ch29OrbitQuotientMoment v bounds hs ⁻¹' frontier (halfspacePolytope v bounds)) = 0 := by
  let μ := ch29OrbitQuotientMoment v bounds hs
  have hμ : Measurable μ := ch30Moment_measurable hD hF hs
  let s := μ ⁻¹' frontier (halfspacePolytope v bounds)
  have hsmeas : MeasurableSet s := hμ isClosed_frontier.measurableSet
  apply ch30AtlasMeasure_null_of_chartNull hD hF (ch30AtlasVolume hD hF)
    (ch30AtlasVolume_restrict_source hD hF) hsmeas
  intro c
  let C := ch29VertexPartialHomeomorph c
  let ν := (volume : Measure (Fin n → ℂ)).restrict C.target
  rw [ch30ChartLebesgue_eq_ambient_map]
  change Measure.map C.symm ν s = 0
  have hc : AEMeasurable (⇑C.symm) ν :=
    C.symm.continuousOn_toFun.aemeasurable C.open_target.measurableSet
  rw [Measure.map_apply_of_aemeasurable hc hsmeas]
  change (volume.restrict C.target) (C.symm ⁻¹' s) = 0
  rw [Measure.restrict_apply' C.open_target.measurableSet, inter_comm]
  exact ch30MomentBoundary_vertexChart_volume_zero hF hs c

/-- The actual descended period-one moment pushes the actual atlas volume
forward to literal Lebesgue on the original moment polytope. -/
theorem ch30AtlasVolume_map_periodOne
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v)) :
    Measure.map (ch29OrbitQuotientMoment v bounds hs) (ch30AtlasVolume hD hF) =
      (volume : Measure (Fin n → ℝ)).restrict (halfspacePolytope v bounds) := by
  obtain ⟨s,hs',he⟩ := hD.1
  obtain ⟨x,hx⟩ := hs'
  have hx' : x ∈ halfspacePolytope v bounds := he.symm ▸ subset_convexHull ℝ _ hx
  obtain ⟨z,hz,-⟩ := ch29Exists_zeroLevel_with_moment v bounds x hx'
  let q : Q := Quotient.mk _ ⟨z,hz⟩
  obtain ⟨c,-⟩ := ch29VertexPartialHomeomorph_cover hD hF q
  exact ch30Moment_map_of_chartAgreement hD.1 hF hs c (ch30AtlasVolume hD hF)
    (ch30Moment_measurable hD hF hs)
    (ch30AtlasVolume_restrict_source_eq_ambient_map hD hF c)
    (ch30AtlasVolume_momentBoundary_null hD hF hs)

/-- Radian coordinates on the actual descended moment divide by 2π;
the support is rescaled and the density is multiplied by (2π)^n. -/
theorem ch30AtlasVolume_map_radian
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds)
    (hs : Function.Surjective (ch28RealProjection v)) :
    Measure.map (ch30RadianRescale ∘ ch29OrbitQuotientMoment v bounds hs)
      (ch30AtlasVolume hD hF) =
      ENNReal.ofReal ((2 * Real.pi)^n) •
        (volume : Measure (Fin n → ℝ)).restrict (ch30RadianRescale '' halfspacePolytope v bounds) :=
  ch30Convert_periodOne_to_radian _ _ _
    (ch30Moment_measurable hD hF hs)
    (ch30AtlasVolume_map_periodOne hD hF hs)

/-- Both exact pushforwards from just the Delzant and facet hypotheses. -/
theorem ch30AtlasVolume_moment_pushforwards
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    let hs := (ch28Projection_surjective_of_delzant v bounds hD hF).2
    let μ := ch29OrbitQuotientMoment v bounds hs
    Measure.map μ (ch30AtlasVolume hD hF) =
      (volume : Measure (Fin n → ℝ)).restrict (halfspacePolytope v bounds) ∧
    Measure.map (ch30RadianRescale ∘ μ) (ch30AtlasVolume hD hF) =
      ENNReal.ofReal ((2 * Real.pi)^n) •
        (volume : Measure (Fin n → ℝ)).restrict (ch30RadianRescale '' halfspacePolytope v bounds) :=
  ⟨ch30AtlasVolume_map_periodOne hD hF _, ch30AtlasVolume_map_radian hD hF _⟩

end CannasHarness.Delzant
#print axioms CannasHarness.Delzant.ch30AtlasVolume_momentBoundary_null
#print axioms CannasHarness.Delzant.ch30AtlasVolume_map_periodOne
#print axioms CannasHarness.Delzant.ch30AtlasVolume_map_radian

#print axioms CannasHarness.Delzant.ch30AtlasVolume_moment_pushforwards
