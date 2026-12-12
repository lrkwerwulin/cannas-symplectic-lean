import CannasHarness.Chapter23OriginalSliceQuotientSmooth
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Ch23SliceQuotientRaw
open Smooth Smooth.Ch23SliceQuotient
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]

theorem raw01_original_POSITIVE_context (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) (hε : 0 < ε) :
    sliceQuotientSmoothStatement ψ p s := sliceQuotientSmooth_of_positive_radius ψ p s hε

theorem raw02_exact_legacy_radius_characterization (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) :
    sliceQuotientSmoothStatement ψ p s ↔ 0 < ε := sliceQuotientSmooth_iff_positive_radius ψ p s

theorem raw03_ACTUAL_zero_restriction_refutation (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) :
    ¬ sliceQuotientSmoothStatement ψ p (zeroRadiusSlice ψ p s) :=
  zeroRadiusSlice_refutes_unrestricted_schema ψ p s

theorem raw04_REAL_original_quotient_and_projection (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) (hε : 0 < ε) :
    let U := s.chart.target
    ∃ hinv : ∀ g x, x ∈ U → ψ.action g x ∈ U,
      letI : MulAction G U := invariantSetAction ψ U hinv
      let r := MulAction.orbitRel G U
      ∃ e : OpenPartialHomeomorph (Quotient r) (EuclideanSpace ℝ (Fin k)),
        e.source = univ ∧ e.target = Metric.ball 0 ε ∧
        ∀ x : U, e (Quotient.mk r x) = (s.chart.symm x.val).2 :=
  positive_slice_actual_quotient_chart ψ p s hε

theorem raw05_NATIVE_atlas_and_both_smooth_directions (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) (hε : 0 < ε) :
    let U := s.chart.target
    ∃ hinv : ∀ g x, x ∈ U → ψ.action g x ∈ U,
      letI : MulAction G U := invariantSetAction ψ U hinv
      let r := MulAction.orbitRel G U
      let Q := Quotient r
      let F := EuclideanSpace ℝ (Fin k)
      ∃ cs : ChartedSpace F Q,
        letI := cs
        IsManifold 𝓘(ℝ,F) ∞ Q ∧ ∃ e : OpenPartialHomeomorph Q F,
          e.source = univ ∧ e.target = Metric.ball 0 ε ∧
          ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e e.source ∧
          ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ e.symm e.target ∧
          ∀ x : U, e (Quotient.mk r x) = (s.chart.symm x.val).2 :=
  sliceQuotientSmooth_of_positive_radius ψ p s hε

theorem raw06_legacy_old_schema_POSITIVITY_NECESSARY (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) :
    sliceQuotientSmoothStatement ψ p s → 0 < ε := old_sliceQuotient_requires_positive_radius ψ p s

theorem raw07_actual_zero_chart_target_empty (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) :
    (zeroRadiusSlice ψ p s).chart.target = ∅ := by
  ext x
  constructor
  · intro hx
    have h := (zeroRadiusSlice ψ p s).chart.map_target hx
    rw [(zeroRadiusSlice ψ p s).source_eq] at h
    have hu := h.2
    simp only [Metric.ball_zero, mem_empty_iff_false] at hu
  · intro hx
    exact False.elim hx

theorem raw08_nonpositive_radius_not_silently_accepted (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) (hε : ε ≤ 0) :
    ¬ sliceQuotientSmoothStatement ψ p s := by
  intro h
  exact (not_lt_of_ge hε) (old_sliceQuotient_requires_positive_radius ψ p s h)

section Original
variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [CompactSpace G] [T2Space G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem raw09_original_free_point_NO_SLICE_WITNESS (ψ : SmoothAction D G E M) (p : M)
    (hp : ψ.stabilizer p = ⊥) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ∃ s : SliceChart ψ p k ε,
      sliceQuotientSmoothStatement ψ p s := original_free_point_has_smooth_slice_quotient ψ p hp

theorem raw10_real_counterexample_from_original_free_point (ψ : SmoothAction D G E M) (p : M)
    (hp : ψ.stabilizer p = ⊥) :
    ∃ (k : ℕ) (s0 : SliceChart ψ p k 0), ¬ sliceQuotientSmoothStatement ψ p s0 :=
  original_free_point_gives_legacy_zero_counterexample ψ p hp
end Original

#print axioms raw01_original_POSITIVE_context
#print axioms raw02_exact_legacy_radius_characterization
#print axioms raw03_ACTUAL_zero_restriction_refutation
#print axioms raw04_REAL_original_quotient_and_projection
#print axioms raw05_NATIVE_atlas_and_both_smooth_directions
#print axioms raw06_legacy_old_schema_POSITIVITY_NECESSARY
#print axioms raw07_actual_zero_chart_target_empty
#print axioms raw08_nonpositive_radius_not_silently_accepted
#print axioms raw09_original_free_point_NO_SLICE_WITNESS
#print axioms raw10_real_counterexample_from_original_free_point
end CannasHarness.Ch23SliceQuotientRaw
