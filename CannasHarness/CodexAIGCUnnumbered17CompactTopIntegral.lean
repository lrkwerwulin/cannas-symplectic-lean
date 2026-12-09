import CannasHarness.CodexAIGCUnnumbered17TopFormPartition
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Compactness.LocallyFinite

/-! Cannas da Silva §17.1, PDF106:b007: obtain the finite data for
integration on an actual compact smooth oriented manifold from
Mathlib's smooth partition of unity. -/
set_option autoImplicit false
noncomputable section

open Set MeasureTheory Module
open scoped Manifold ContDiff BigOperators

namespace CannasHarness.Smooth.Ch17CompactTopIntegral

open Ch17TopFormChartIntegral Ch17TopFormPartition Ch17HodgeOverlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ}

/-- An actual compact manifold admits finite smooth chart cutoffs. The
finite index is the set of nonzero members of Mathlib's locally finite
subordinate smooth partition of unity. -/
theorem exists_finiteChartCutoffs :
    ∃ s : Finset M, Nonempty (FiniteChartCutoffs (↥s) E M) := by
  classical
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source 𝓘(ℝ,E) M
  have hfin := ρ.locallyFinite.finite_nonempty_of_compact
  let s := hfin.toFinset
  refine ⟨s, ⟨{
    center := Subtype.val
    weight := fun i => ρ i.val
    smooth := fun i => (ρ i.val).contMDiff
    compact := fun _ => isClosed_closure.isCompact
    subordinate := fun i => hρ i.val
    total := ?_ }⟩⟩
  intro x
  rw [Finset.sum_coe_sort s (fun i : M => ρ i x)]
  apply ρ.sum_finsupport' x (mem_univ x)
  intro i hi
  apply hfin.mem_toFinset.mpr
  exact ⟨x, (ρ.mem_finsupport x).mp hi⟩

/-- An explicit choice of finite smooth chart cutoffs for a compact manifold;
its use in integration is independent of the choice on smooth forms. -/
def compactChartCutoffs :
    Σ s : Finset M, FiniteChartCutoffs (↥s) E M :=
  let h := exists_finiteChartCutoffs (E := E) (M := M)
  ⟨Classical.choose h, Classical.choice (Classical.choose_spec h)⟩

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Scalar integral of a native top form on a compact manifold. The
choice-independence theorem is stated for smooth forms on a positive atlas. -/
def compactTopIntegral (b : Basis (Fin n) ℝ E) (A : Form E M n) : ℝ :=
  finiteTopIntegral μ b A (compactChartCutoffs (E := E) (M := M)).2

variable {ι : Type*} [Fintype ι]

theorem compactTopIntegral_eq_partition (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (A : Form E M n) (hA : A.IsSmooth) (P : FiniteChartCutoffs ι E M) :
    compactTopIntegral μ b A = finiteTopIntegral μ b A P :=
  finiteTopIntegral_independent μ b ho A hA _ P

theorem compactTopIntegral_eq_singleChart (b : Basis (Fin n) ℝ E) (ho : PositiveAtlas b M)
    (A : Form E M n) (hA : A.IsSmooth) (p : M) {K : Set M}
    (hc : IsCompact K) (hk : K ⊆ (chartAt E p).source) (hz : ∀ x ∉ K, A x = 0) :
    compactTopIntegral μ b A = topFormChartIntegral μ b A p (chartAt E p).target :=
  finiteTopIntegral_singleChart μ b ho A hA _ p hc hk hz

#print axioms exists_finiteChartCutoffs
#print axioms compactChartCutoffs
#print axioms compactTopIntegral
#print axioms compactTopIntegral_eq_partition
#print axioms compactTopIntegral_eq_singleChart

end CannasHarness.Smooth.Ch17CompactTopIntegral
