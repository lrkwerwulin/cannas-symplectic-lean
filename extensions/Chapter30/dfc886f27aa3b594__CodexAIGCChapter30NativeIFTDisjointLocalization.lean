import CannasHarness.CodexAIGCChapter30NativeIFTOriginalCartanLocalization

/-! Exact finite Hausdorff separation and invariant chart restriction. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000

noncomputable section
open scoped ContDiff Manifold BigOperators Topology InnerProductSpace
open Module Set Filter Metric MeasureTheory
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeCartanExcision.NativeCircleAction

namespace CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {a : NativeCircleAction E M} {x : M}
  {m : ℕ} {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}
  (C : NativePositiveWeightedIFTChart a x b₀)

def invariantRestrict (U : TopologicalSpace.Opens M) (hx : x ∈ U) (hU : StableOpen a U) :
    NativePositiveWeightedIFTChart a x b₀ := by
  let Q := C.chart.restrOpen (U : Set M) U.isOpen
  have hs (y : M) : y ∈ Q.source ↔ y ∈ C.chart.source ∧ y ∈ U := Iff.rfl
  refine ⟨Q,C.weights,C.nonzero_weights,(hs x).2 ⟨C.center_mem,hx⟩,C.center_zero,?_,?_,?_,?_,?_,?_⟩
  · intro y hy
    exact C.old_source ((hs y).1 hy).1
  · intro g y hy
    have h := (hs y).1 hy
    exact (hs _).2 ⟨C.stable_source g y h.1,hU g y h.2⟩
  · intro g y hy
    exact C.equivariant g y ((hs y).1 hy).1
  · exact C.smooth.mono fun y hy => ((hs y).1 hy).1
  · apply C.smooth_inv.mono
    intro z hz
    have hy := (hs (Q.symm z)).1 (Q.map_target hz)
    have he : C.chart (Q.symm z) = z := Q.right_inv hz
    rw [← he]
    exact C.chart.map_source hy.1
  · intro y hy
    exact C.positive_transition y ((hs y).1 hy).1

theorem invariantRestrict_source_subset (U : TopologicalSpace.Opens M) (hx : x ∈ U)
    (hU : StableOpen a U) : (C.invariantRestrict U hx hU).chart.source ⊆ U :=
  inter_subset_right

theorem invariantRestrict_weights (U : TopologicalSpace.Opens M) (hx : x ∈ U)
    (hU : StableOpen a U) :
    (C.invariantRestrict U hx hU).weights = C.weights := rfl

end CannasHarness.Smooth.NativeCartanExcision.NativePositiveWeightedIFTChart

namespace CannasHarness.Smooth.NativeCartanExcision
open NativePositiveWeightedIFTChart

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M] [Fintype ι]
  {a : NativeCircleAction E M} {p : ι → M} {m : ℕ}
  {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}

/-- Finite distinct fixed chart centers have genuine pairwise disjoint
invariant chart shrinks, preserving each previously computed sign and weight. -/
theorem exists_disjointWeightedChartShrinks (hp : Function.Injective p)
    (C : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀) :
    ∃ D : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀,
      Pairwise (fun i j => Disjoint (D i).chart.source (D j).chart.source) ∧
        ∀ i, (D i).weights = (C i).weights := by
  classical
  obtain ⟨O,hO,hdisj⟩ := (finite_range p).t2_separation
  let W (i : ι) : TopologicalSpace.Opens M := ⟨O (p i),(hO (p i)).2⟩
  let U (i : ι) := circleInvariantCore a (W i)
  have hc (i : ι) : p i ∈ U i := circleInvariantCore_contains_fixed a (W i)
    (C i).center_fixed (hO (p i)).1
  have hs (i : ι) : StableOpen a (U i) := circleInvariantCore_stable a (W i)
  let D (i : ι) := (C i).invariantRestrict (U i) (hc i) (hs i)
  have hsub (i : ι) : (D i).chart.source ⊆ O (p i) :=
    ((C i).invariantRestrict_source_subset (U i) (hc i) (hs i)).trans (circleInvariantCore_subset a (W i))
  refine ⟨D,fun i j hij => ?_,fun i => (C i).invariantRestrict_weights (U i) (hc i) (hs i)⟩
  exact (hdisj (mem_range_self i) (mem_range_self j) (fun h => hij (hp h))).mono (hsub i) (hsub j)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  [IsManifold 𝓘(ℝ,E) ∞ M] [CompactSpace M]

/-- Genuine original coefficient formula, now with disjointness
proved by shrinking arbitrary computed centered charts. The remaining
geometric inputs are the chosen positive atlas, actual weighted charts
and one fallback ordinary normalized moving connection. -/
theorem genuineWeightedExcision_fromFiniteFixedCharts
    (hp : Function.Injective p) (C : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀)
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex m)) M)
    (hfixed : (a.movingLocus : Set M)ᶜ = range p)
    (θ₀ : NativeCircleConnection a.movingAction)
    (α : NativeEvenInvariantForms a) (hα : NativeEvenCartanEquations a (m+1) α) :
    compactTopIntegral (weightedReferenceMeasure b₀) (b₀.reindex (weightedShellIndex m))
      (regradeForm (by omega : 2*(m+1)=(m*2+1)+1) (α (m+1)).val) =
      ∑ i, nativeZeroScalar (α 0).val (p i) *
        ((2*Real.pi)^(m+1) / ∏ j, ((C i).weights j : ℝ)) := by
  obtain ⟨D,hdisj,hw⟩ := exists_disjointWeightedChartShrinks hp C
  simpa only [hw] using genuineWeightedExcision_originalCartanCoefficients D ho hfixed hdisj θ₀ α hα

/-- If the fixed-point representations preserve the literal chosen
model inner product, the actual weighted charts can also be constructed,
rather than supplied. The smooth invariant metric is explicit data. -/
theorem genuineWeightedExcision_fromOrthogonalFixedRepresentation
    (hp : Function.Injective p) (hfixed : a.fixedLocus = range p)
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex m)) M)
    (horth : ∀ i (g : Circle) (v w : E),
      ⟪a.translateD g (p i) v,a.translateD g (p i) w⟫_ℝ = ⟪v,w⟫_ℝ)
    (metric : NativeInvariantRiemannianMetric a)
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
    exact exists_nativePositiveWeightedIFTChart hi hd (horth i) (0 : Fin (m+1)) b₀
  let C (i : ι) := Classical.choice (hC i)
  have hm : (a.movingLocus : Set M)ᶜ = range p := by
    change a.fixedLocusᶜᶜ = range p
    rw [compl_compl,hfixed]
  exact ⟨C,genuineWeightedExcision_fromFiniteFixedCharts hp C ho hm metric.movingConnection α hα⟩

end CannasHarness.Smooth.NativeCartanExcision
