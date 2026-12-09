import CannasHarness.CodexAIGCChapter30NativeUnitaryWeightedIFT

/-! The original real fixed point formula does not require the
chosen model inner product to be invariant at each fixed point. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000

noncomputable section
open scoped ContDiff Manifold BigOperators Topology
open Module Set Filter Metric MeasureTheory
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCartanExcision
open NativePositiveWeightedIFTChart

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [Fintype ι]
  {a : NativeCircleAction E M} {p : ι → M} {m : ℕ}
  {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}

/-- The actual real fixed-point localization formula for compact
positive-oriented manifolds with finitely many fixed points.
The weighted charts and all signed integer weights are constructed
without a chosen-model isometry hypothesis. One actual global normalized
moving-locus connection remains input in this formulation. -/
theorem genuineWeightedExcision_fromFiniteFixedPoints
    (hp : Function.Injective p) (hfixed : a.fixedLocus = range p)
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex m)) M)
    (θ₀ : NativeCircleConnection a.movingAction)
    (α : NativeEvenInvariantForms a) (hα : NativeEvenCartanEquations a (m+1) α) :
    ∃ C : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀,
      compactTopIntegral (weightedReferenceMeasure b₀) (b₀.reindex (weightedShellIndex m))
        (regradeForm (by omega : 2*(m+1)=(m*2+1)+1) (α (m+1)).val) =
        ∑ i, nativeZeroScalar (α 0).val (p i) *
          ((2*Real.pi)^(m+1) / ∏ j, ((C i).weights j : ℝ)) := by
  classical
  have hC (i : ι) : Nonempty (NativePositiveWeightedIFTChart a (p i) b₀) := by
    have hi : p i ∈ a.fixedLocus := hfixed.symm ▸ mem_range_self i
    have hf : (range p \ {p i}).Finite := (finite_range p).subset sdiff_subset
    have hn : p i ∉ range p \ {p i} := fun h => h.2 (mem_singleton _)
    have hd : ∀ᶠ x in 𝓝 (p i), x ∈ a.fixedLocus → x = p i := by
      filter_upwards [hf.isClosed.isOpen_compl.mem_nhds hn] with x hx hfx
      by_contra hh
      exact hx ⟨hfixed ▸ hfx,hh⟩
    exact exists_nativeWeightedIFTChart_unitarized hi hd (0 : Fin (m+1)) b₀
  let C (i : ι) := Classical.choice (hC i)
  have hm : (a.movingLocus : Set M)ᶜ = range p := by
    change a.fixedLocusᶜᶜ = range p
    rw [compl_compl,hfixed]
  exact ⟨C,genuineWeightedExcision_fromFiniteFixedCharts hp C ho hm θ₀ α hα⟩

/-- Under an actually supplied smooth invariant Riemannian metric, the
fallback connection is computed from the true infinitesimal generator.
This needs no further compatibility of the metric with the working model. -/
theorem genuineWeightedExcision_fromInvariantMetric
    (hp : Function.Injective p) (hfixed : a.fixedLocus = range p)
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex m)) M)
    (metric : NativeInvariantRiemannianMetric a)
    (α : NativeEvenInvariantForms a) (hα : NativeEvenCartanEquations a (m+1) α) :
    ∃ C : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀,
      compactTopIntegral (weightedReferenceMeasure b₀) (b₀.reindex (weightedShellIndex m))
        (regradeForm (by omega : 2*(m+1)=(m*2+1)+1) (α (m+1)).val) =
        ∑ i, nativeZeroScalar (α 0).val (p i) *
          ((2*Real.pi)^(m+1) / ∏ j, ((C i).weights j : ℝ)) :=
  genuineWeightedExcision_fromFiniteFixedPoints hp hfixed ho metric.movingConnection α hα

end CannasHarness.Smooth.NativeCartanExcision
