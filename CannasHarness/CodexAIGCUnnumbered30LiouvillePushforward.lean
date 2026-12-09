import CannasHarness.CodexAIGCUnnumbered30ActualLiouville
import CannasHarness.CodexAIGCUnnumbered30GlobalMomentMeasure
set_option autoImplicit false

noncomputable section
open Set MeasureTheory Topology
open scoped ENNReal
namespace CannasHarness.Delzant

variable {n d : ℕ} {v : Fin d → Fin n → ℤ} {bounds : Fin d → ℝ}
local instance ch30LiouvillePushBorelMeasurable : MeasurableSpace (ch29KernelOrbitQuotient v bounds) := borel _

/-- The concrete toric volume assertion of §30.1, explicitly on the textbook's
Liouville measure rather than on a chart model. -/
theorem ch30RealVertexLiouvilleMeasure_moment_pushforwards
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    let hs := (ch28Projection_surjective_of_delzant v bounds hD hF).2
    let μ := ch29OrbitQuotientMoment v bounds hs
    letI := ch30RealVertexChartedSpace hD hF
    letI := ch30RealVertexIsManifold hD hF
    let ν := (ch30RealVertexLiouvilleMeasure hD hF).measure
    Measure.map μ ν = (volume : Measure (Fin n → ℝ)).restrict (halfspacePolytope v bounds) ∧
    Measure.map (ch30RadianRescale ∘ μ) ν =
      ENNReal.ofReal ((2 * Real.pi)^n) •
        (volume : Measure (Fin n → ℝ)).restrict (ch30RadianRescale '' halfspacePolytope v bounds) :=
  ch30AtlasVolume_moment_pushforwards hD hF

/-- The total symplectic volume, in the book's radian normalization. -/
theorem ch30RealVertexLiouvilleMeasure_univ
    (hD : IsDelzant (halfspacePolytope v bounds)) (hF : IsFacetPresentation v bounds) :
    letI := ch30RealVertexChartedSpace hD hF
    letI := ch30RealVertexIsManifold hD hF
    (ch30RealVertexLiouvilleMeasure hD hF).measure univ =
      ENNReal.ofReal ((2 * Real.pi)^n) *
        (volume : Measure (Fin n → ℝ)) (ch30RadianRescale '' halfspacePolytope v bounds) := by
  let hs := (ch28Projection_surjective_of_delzant v bounds hD hF).2
  let μ := ch29OrbitQuotientMoment v bounds hs
  letI := ch30RealVertexChartedSpace hD hF
  letI := ch30RealVertexIsManifold hD hF
  let ν := (ch30RealVertexLiouvilleMeasure hD hF).measure
  letI := ch29VertexChartedSpace hD hF
  letI : BorelSpace (ch29KernelOrbitQuotient v bounds) := ⟨rfl⟩
  have hμ : Measurable μ := (ch29OrbitQuotientMoment_contMDiff hD hF hs).continuous.measurable
  have hr : Measurable (ch30RadianRescale (n := n)) :=
    ((2 * Real.pi)⁻¹ • ContinuousLinearMap.id ℝ (Fin n → ℝ)).continuous.measurable
  have h := congrArg (fun m : Measure (Fin n → ℝ) ↦ m univ)
    (ch30RealVertexLiouvilleMeasure_moment_pushforwards hD hF).2
  change (Measure.map (ch30RadianRescale ∘ μ) ν) univ = _ at h
  rw [Measure.map_apply (hr.comp hμ) MeasurableSet.univ, preimage_univ] at h
  simpa using h

#print axioms ch30RealVertexLiouvilleMeasure_moment_pushforwards
#print axioms ch30RealVertexLiouvilleMeasure_univ
end CannasHarness.Delzant
