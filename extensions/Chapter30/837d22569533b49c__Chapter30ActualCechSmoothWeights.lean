import CannasHarness.Chapter30ActualWeightedCechAlgebra
import Mathlib.Topology.Compactness.LocallyFinite
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! Retain the true original cover. On a compact base the
actual smooth subordinate partition has finitely many globally
nonzero summands. Subordination uses topological support, so
omitted summands vanish on a germ (also for differentiating). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter Topology Manifold Function
open scoped BigOperators ContDiff Manifold
namespace CannasHarness.Smooth.Ch30NativeChern

variable {E B ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace B] [ChartedSpace E B]
local notation "IB" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

structure BookNativeCechSmoothWeights (U : ι→Set B) extends BookFiniteCechWeights U where
  smooth : ∀ i,ContMDiff IB IR ∞ (weight i)
  topSupport : ∀ i,tsupport (weight i)⊆U i

theorem exists_book_native_cech_smooth_weights
    [FiniteDimensional ℝ E] [IsManifold IB ∞ B] [T2Space B] [CompactSpace B]
    (U : ι→Set B) (hU : ∀ i,IsOpen (U i)) (hCov : ∀ x,∃ i,x∈U i) :
    Nonempty (BookNativeCechSmoothWeights (E:=E) U) := by
  classical
  have hCover : (univ : Set B)⊆⋃ i,U i := by
    intro x _
    exact mem_iUnion.mpr (hCov x)
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate IB isClosed_univ U hU hCover
  let ρ : ι→B→ℝ := fun i => p i
  have hFin : {i : ι | (Function.support (ρ i)).Nonempty}.Finite :=
    p.locallyFinite.finite_nonempty_of_compact
  let K := hFin.toFinset
  have hSum (x : B) : ∑ i∈K,ρ i x=1 := by
    have hk : Function.support (fun i => ρ i x) ⊆ K := by
      intro i hi
      exact (Set.Finite.mem_toFinset hFin).mpr ⟨x,hi⟩
    rw [←finsum_eq_sum_of_support_subset _ hk]
    exact p.sum_eq_one (mem_univ x)
  have hIn (i : ι) (x : B) (hi : ρ i x≠0) : x∈U i :=
    hp i (subset_closure hi)
  exact ⟨⟨⟨K,ρ,fun i _ x hx => hIn i x hx,hSum⟩,fun i => (p i).contMDiff,hp⟩⟩

theorem book_native_cech_weight_mul_smoothOn {U : ι→Set B}
    (w : BookNativeCechSmoothWeights (E:=E) U) (j : ι) (S : Set B)
    (hS : IsOpen S) (hU : IsOpen (U j)) (g : B→ℝ)
    (hg : ContMDiffOn IB IR ∞ g (S∩U j)) :
    ContMDiffOn IB IR ∞ (fun x => w.weight j x*g x) S := by
  intro x hx
  by_cases hj : x∈U j
  · have h := hg.contMDiffAt ((hS.inter hU).mem_nhds ⟨hx,hj⟩)
    exact ((w.smooth j).contMDiffAt.mul h).contMDiffWithinAt
  · have h0 : w.weight j =ᶠ[𝓝 x] (0:B→ℝ) :=
      notMem_tsupport_iff_eventuallyEq.mp (fun hy => hj (w.topSupport j hy))
    have he : (fun y => w.weight j y*g y)=ᶠ[𝓝 x] (0:B→ℝ) := by
      filter_upwards [h0] with y hy
      change w.weight j y=0 at hy
      rw [hy,zero_mul]
      rfl
    exact ((contMDiffAt_const (I:=IB) (I':=IR) (n:=∞) (c:=0)).congr_of_eventuallyEq he).contMDiffWithinAt

/-- Smoothness of an actual weighted 0-cochain descent, not
an assumed smooth extension of a local overlap potential. -/
theorem book_native_cech_weight_one_smoothOn {U : ι→Set B}
    (w : BookNativeCechSmoothWeights (E:=E) U) (hU : ∀ i,IsOpen (U i))
    (g : ι→ι→B→ℝ) (hg : ∀ i j, ContMDiffOn IB IR ∞ (g i j) (U i∩U j))
    (i : ι) :
    ContMDiffOn IB IR ∞ (bookCechWeightOne w.toBookFiniteCechWeights g i) (U i) := by
  change ContMDiffOn IB IR ∞ (fun x => ∑ k∈w.keys,w.weight k x • g k i x) (U i)
  simp only [smul_eq_mul]
  apply contMDiffOn_finsetSum
  intro k _
  exact book_native_cech_weight_mul_smoothOn w k (U i) (hU i) (hU k) (g k i)
    ((hg k i).mono (fun _ hx => ⟨hx.2,hx.1⟩))

/-- Smooth real lift of a smooth real extension of an
integral locally constant cocycle on its true overlaps. -/
theorem book_native_cech_weight_two_smoothOn {U : ι→Set B}
    (w : BookNativeCechSmoothWeights (E:=E) U) (hU : ∀ i,IsOpen (U i))
    (n : ι→ι→ι→B→ℝ)
    (hn : ∀ i j k,ContMDiffOn IB IR ∞ (n i j k) (U i∩U j∩U k))
    (i j : ι) :
    ContMDiffOn IB IR ∞ (bookCechWeightTwo w.toBookFiniteCechWeights n i j) (U i∩U j) := by
  change ContMDiffOn IB IR ∞ (fun x => ∑ k∈w.keys,w.weight k x • n k i j x) (U i∩U j)
  simp only [smul_eq_mul]
  apply contMDiffOn_finsetSum
  intro k _
  exact book_native_cech_weight_mul_smoothOn w k (U i∩U j) ((hU i).inter (hU j)) (hU k)
    (n k i j) ((hn k i j).mono (fun _ hx => ⟨⟨hx.2,hx.1.1⟩,hx.1.2⟩))

#print axioms exists_book_native_cech_smooth_weights
#print axioms book_native_cech_weight_mul_smoothOn
#print axioms book_native_cech_weight_one_smoothOn
#print axioms book_native_cech_weight_two_smoothOn
end CannasHarness.Smooth.Ch30NativeChern
