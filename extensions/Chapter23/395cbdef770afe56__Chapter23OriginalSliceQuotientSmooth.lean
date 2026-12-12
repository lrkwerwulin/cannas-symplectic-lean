import CannasHarness.Chapter23ActualSliceQuotientChart
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 24000000
noncomputable section
open Set Filter Topology ChartedSpace
open scoped Manifold ContDiff
namespace CannasHarness.Smooth.Ch23SliceQuotient
section OneChart
variable {F Q : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace Q]

/-- Native single-chart structure on the EXISTING topological space, not
transporting or replacing the orbit quotient topology. -/
@[implicit_reducible] def singleFullChart (c : OpenPartialHomeomorph Q F) (hc : c.source = univ) : ChartedSpace F Q where
  atlas := {c}
  chartAt _ := c
  mem_chart_source q := hc.symm ▸ mem_univ q
  chart_mem_atlas _ := mem_singleton c

theorem singleFullChart_isManifold (c : OpenPartialHomeomorph Q F) (hc : c.source = univ) :
    letI := singleFullChart c hc
    IsManifold 𝓘(ℝ,F) ∞ Q := by
  letI := singleFullChart c hc
  apply isManifold_of_contDiffOn
  intro u v hu hv
  have hu' : u = c := mem_singleton_iff.mp hu
  have hv' : v = c := mem_singleton_iff.mp hv
  subst u
  subst v
  have hself : ContDiffOn ℝ ∞ (c.symm.trans c : F → F) (c.symm.trans c).source := by
    apply contDiffOn_id.congr
    intro x hx
    exact c.right_inv hx.1
  simpa only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, range_id,
    Function.comp_id, Function.id_comp, preimage_id, inter_univ] using hself

#print axioms singleFullChart
#print axioms singleFullChart_isManifold
end OneChart

variable {D G E M : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace M] [ChartedSpace E M]

/-- ORIGINAL23.8 in its source POSITIVE-radius context: actual original
invariant-neighborhood orbit quotient, native smooth atlas, one full chart
onto the actual ball, both directions genuinely smooth in THAT atlas,
and the ORIGINAL projection's literal inverse-product coordinate formula.
No quotient smoothness, topology transport or atlas witness is an input. -/
theorem sliceQuotientSmooth_of_positive_radius (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) (hε : 0 < ε) :
    sliceQuotientSmoothStatement ψ p s := by
  let F := EuclideanSpace ℝ (Fin k)
  let U := s.chart.target
  obtain ⟨hinv,hchart⟩ := positive_slice_actual_quotient_chart ψ p s hε
  letI : MulAction G U := invariantSetAction ψ U hinv
  let r := MulAction.orbitRel G U
  let Q := Quotient r
  obtain ⟨c,hc,hct,hread⟩ := hchart
  let cs : ChartedSpace F Q := singleFullChart c hc
  letI : ChartedSpace F Q := cs
  have hm : IsManifold 𝓘(ℝ,F) ∞ Q := singleFullChart_isManifold c hc
  letI := hm
  have hF : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ c c.source := by
    change ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F (c.symm 0)) (chartAt F (c.symm 0)).source
    exact contMDiffOn_chart
  have hI : ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ c.symm c.target := by
    change ContMDiffOn 𝓘(ℝ,F) 𝓘(ℝ,F) ∞ (chartAt F (c.symm 0)).symm (chartAt F (c.symm 0)).target
    exact contMDiffOn_chart_symm
  exact ⟨hinv,cs,hm,c,hc,hct,hF,hI,hread⟩

/-- The exact limitation of the historical unrestricted schema is explicit:
for ANY actual SliceChart it holds iff its radius is positive. The original
book23.8 is proved in its preceding small-positive-radius context. -/
theorem sliceQuotientSmooth_iff_positive_radius (ψ : SmoothAction D G E M) (p : M)
    {k : ℕ} {ε : ℝ} (s : SliceChart ψ p k ε) :
    sliceQuotientSmoothStatement ψ p s ↔ 0 < ε :=
  ⟨old_sliceQuotient_requires_positive_radius ψ p s,
    sliceQuotientSmooth_of_positive_radius ψ p s⟩

#print axioms sliceQuotientSmooth_of_positive_radius
#print axioms sliceQuotientSmooth_iff_positive_radius
section OriginalFreePoint
variable [FiniteDimensional ℝ D] [FiniteDimensional ℝ E]
  [CompactSpace G] [T2Space G] [LieGroup 𝓘(ℝ,D) ∞ G]
  [T2Space M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Original23.5 data alone construct a genuine positive slice and its
actual smooth quotient; NO slice or quotient witness is an input. -/
theorem original_free_point_has_smooth_slice_quotient (ψ : SmoothAction D G E M) (p : M)
    (hp : ψ.stabilizer p = ⊥) :
    ∃ (k : ℕ) (ε : ℝ), 0 < ε ∧ ∃ s : SliceChart ψ p k ε,
      sliceQuotientSmoothStatement ψ p s := by
  obtain ⟨k,ε,hε,_hdim,⟨s⟩⟩ := Ch23FreeBallSlice.freeSlice ψ p hp
  exact ⟨k,ε,hε,s,sliceQuotientSmooth_of_positive_radius ψ p s hε⟩

/-- Actual original free-point data also yield a native ZERO-radius
counterexample to the old unqualified API, by restricting that very slice.
This does not refute the book's positive-radius Cor23.8. -/
theorem original_free_point_gives_legacy_zero_counterexample (ψ : SmoothAction D G E M) (p : M)
    (hp : ψ.stabilizer p = ⊥) :
    ∃ (k : ℕ) (s0 : SliceChart ψ p k 0), ¬ sliceQuotientSmoothStatement ψ p s0 := by
  obtain ⟨k,ε,_hε,_hdim,⟨s⟩⟩ := Ch23FreeBallSlice.freeSlice ψ p hp
  exact ⟨k,zeroRadiusSlice ψ p s,zeroRadiusSlice_refutes_unrestricted_schema ψ p s⟩

#print axioms original_free_point_has_smooth_slice_quotient
#print axioms original_free_point_gives_legacy_zero_counterexample
end OriginalFreePoint
end CannasHarness.Smooth.Ch23SliceQuotient
