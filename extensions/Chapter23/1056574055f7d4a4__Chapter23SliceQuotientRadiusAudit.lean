import CannasHarness.Chapter23OriginalFreeLocus
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch23SliceQuotient
variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]

/-- The old unrestricted schema omits positive radius. Its TOTAL inverse
from Euclidean space to the true quotient forces that quotient nonempty,
hence forces the original literal ball to have positive radius. -/
theorem old_sliceQuotient_requires_positive_radius (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) :
    sliceQuotientSmoothStatement ψ p s → 0 < ε := by
  rintro ⟨hinv, cs, _hm, e, _hs, _ht, _hF, _hI, _hread⟩
  let U := s.chart.target
  letI : MulAction G U := invariantSetAction ψ U hinv
  let Q := Quotient (MulAction.orbitRel G U)
  let q : Q := e.symm 0
  let x : U := q.out
  have hx := s.chart.map_target x.property
  have hu : (s.chart.symm x.val).2 ∈ Metric.ball 0 ε := (s.source_eq ▸ hx).2
  exact lt_of_le_of_lt dist_nonneg hu

/-- A genuine native slice gives an actual ZERO-radius SliceChart by
restriction, retaining its total maps. No fabricated empty chart witness. -/
def zeroRadiusSlice (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) : SliceChart ψ p k 0 where
  chart := s.chart.restrOpen ∅ isOpen_empty
  source_eq := by simp only [OpenPartialHomeomorph.restrOpen_source, inter_empty,
    Metric.ball_zero, prod_empty]
  centered := s.centered
  smooth := s.smooth.mono (fun _ hx => hx.1)
  smooth_inverse := s.smooth_inverse.mono (fun _ hx => hx.1)
  action_formula := by
    intro _g u hu
    simp only [Metric.ball_zero, mem_empty_iff_false] at hu

/-- Exact native refutation of the unrestricted old schema on the actual
zero-radius restriction. The book's POSITIVE-radius Cor23.8 is unaffected. -/
theorem zeroRadiusSlice_refutes_unrestricted_schema (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) :
    ¬ sliceQuotientSmoothStatement ψ p (zeroRadiusSlice ψ p s) := by
  intro h
  exact (lt_irrefl 0) (old_sliceQuotient_requires_positive_radius ψ p _ h)

#print axioms old_sliceQuotient_requires_positive_radius
#print axioms zeroRadiusSlice
#print axioms zeroRadiusSlice_refutes_unrestricted_schema
end CannasHarness.Smooth.Ch23SliceQuotient
