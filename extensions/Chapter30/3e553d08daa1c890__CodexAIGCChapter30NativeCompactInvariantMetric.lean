import CannasHarness.CodexAIGCChapter30NativeHaarScalarMetric

/-! A genuine compact-manifold invariant Riemannian metric, and its
use in the real fixed-point formula. The metric is constructed and not
a hypothesis; the normalization of the Cartan differential is unchanged. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7000000

noncomputable section
open scoped ContDiff Manifold Topology BigOperators
open Module Set Filter Metric MeasureTheory
open ContinuousLinearMap
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeOrientedIntegration

namespace CannasHarness.Smooth.NativeCartanExcision
open NativePositiveWeightedIFTChart

section Construction

variable {E M J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [Fintype J]
  (a : NativeCircleAction E M)

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ,E) ∞ M] in
theorem nativeMetricInChart_sum (B : J → M → NativeMetricTensor E) (p : M) (y : E) :
    nativeMetricInChart (fun x => ∑ j, B j x) p y = ∑ j, nativeMetricInChart (B j) p y := by
  ext v w
  simp only [nativeMetricInChart,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply,_root_.sum_apply]

/-- A finite jointly tangent-separating family of smooth scalar tests
gives a genuine positive invariant metric by averaging the exact
rank-one pullback tensors. -/
def nativeInvariantMetric_of_scalarTests
    (f : J → M → ℝ) (hf : ∀ j, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (f j))
    (hsep : ∀ x (v : E), (∀ j, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (f j) x v = 0) → v = 0) :
    NativeInvariantRiemannianMetric a where
  tensor x := ∑ j, haarScalarMetric a (f j) (hf j) x
  chartSmooth p y hy := by
    have he : nativeMetricInChart (fun x => ∑ j, haarScalarMetric a (f j) (hf j) x) p =
        fun z => ∑ j, nativeMetricInChart (haarScalarMetric a (f j) (hf j)) p z :=
      funext (nativeMetricInChart_sum _ p)
    rw [he]
    exact ContDiffAt.sum fun j _ => haarScalarMetric_chartSmooth a (f j) (hf j) p hy
  symmetric x v w := by
    simp only [_root_.sum_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [haarScalarMetric_apply a (f j) (hf j),haarScalarMetric_apply a (f j) (hf j)]
    apply integral_congr_ae
    exact Eventually.of_forall fun _ => mul_comm _ _
  positive x v hv := by
    simp only [_root_.sum_apply]
    have he : ∃ j, mfderiv 𝓘(ℝ,E) 𝓘(ℝ,ℝ) (f j) x v ≠ 0 := by
      by_contra! h
      exact hv (hsep x v h)
    obtain ⟨j,hj⟩ := he
    exact Finset.sum_pos' (fun k _ => haarScalarMetric_self_nonneg a (f k) (hf k) x v)
      ⟨j,Finset.mem_univ j,haarScalarMetric_self_pos a (f j) (hf j) x v hj⟩
  invariant g x v w := by
    simp only [_root_.sum_apply]
    exact Finset.sum_congr rfl (fun j _ => haarScalarMetric_invariant a (f j) (hf j) g x v w)

variable {κ : Type*} [Fintype κ] [T2Space M] [CompactSpace M]

/-- Construct a smooth invariant Riemannian metric from the finite
partition that actually exists on the specified compact Hausdorff
finite-dimensional real manifold. -/
def nativeCompactInvariantMetric (b : Basis κ ℝ E) : NativeInvariantRiemannianMetric a := by
  let P := (compactChartCutoffs (E := E) (M := M)).2
  exact nativeInvariantMetric_of_scalarTests a (nativeFiniteScalarTest P b)
    (nativeFiniteScalarTest_smooth P b)
    (fun x v h => nativeFiniteScalarTest_differentials_separate P b (x := x) (v := v) h)

end Construction

section Localization

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [CompactSpace M]
  (a : NativeCircleAction E M) {m : ℕ} (b₀ : Basis (Fin (m+1) × Fin 2) ℝ E)

/-- Genuine real circle localization on the compact boundaryless
models and positive atlas of the project, with no prescribed
metric, local charts, primitive, or orthogonality data.
The finite set of actual fixed points is used as the summation index. -/
theorem genuineWeightedExcision_compactReal
    (hfixed : a.fixedLocus.Finite)
    (ho : PositiveAtlas (b₀.reindex (weightedShellIndex m)) M)
    (α : NativeEvenInvariantForms a) (hα : NativeEvenCartanEquations a (m+1) α) :
    letI : Fintype a.fixedLocus := hfixed.fintype
    ∃ C : ∀ x : a.fixedLocus, NativePositiveWeightedIFTChart (n := m+1) a x.val b₀,
      compactTopIntegral (weightedReferenceMeasure (n := m+1) b₀) (b₀.reindex (weightedShellIndex m))
        (regradeForm (by omega : 2*(m+1)=(m*2+1)+1) (α (m+1)).val) =
        ∑ x : a.fixedLocus, nativeZeroScalar (α 0).val x.val *
          ((2*Real.pi)^(m+1) / ∏ j, ((C x).weights j : ℝ)) := by
  letI : Fintype a.fixedLocus := hfixed.fintype
  exact genuineWeightedExcision_fromInvariantMetric Subtype.val_injective
    (by rw [Subtype.range_coe]) ho (nativeCompactInvariantMetric a b₀) α hα

end Localization

end CannasHarness.Smooth.NativeCartanExcision
