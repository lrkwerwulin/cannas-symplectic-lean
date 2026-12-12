import CannasHarness.Chapter13SmoothMetricChartContributions
import Mathlib.Topology.Compactness.SigmaCompact

/-! New scoped reproof/adaptation of BookSmoothMetricExhaustion with independently reconstructed chart cutoff; not a recovered old provider. -/
/-! # The book's actual smooth Riemannian metric exists
Each compact shell of an exhaustion has finitely many positive chart
contributions. Their supports are confined to an adjacent open band.
The pointwise sum stabilizes locally, so it is an actual smooth positive
metric in the precise sense of the book, with no normalization needed.
This proves the prerequisite invoked just before Corollary 12.7, not an
additional numbered theorem. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Filter
open scoped Manifold ContDiff Topology BigOperators
namespace CannasHarness.Smooth.Ch13SmoothMetricExhaustion

open Ch13SmoothMetricChartContributions

section Shells

variable {X : Type*} [TopologicalSpace X]

def shell (K : CompactExhaustion X) (n : ℕ) : Set X :=
  K n \ interior (K.shiftr n)

def band (K : CompactExhaustion X) (n : ℕ) : Set X :=
  interior (K (n+1)) \ K.shiftr.shiftr n

theorem mem_shell_find (K : CompactExhaustion X) (x : X) :
    x ∈ shell K (K.find x) := by
  have h := K.mem_sdiff_shiftr_find x
  exact ⟨K.mem_find x,fun hI => h.2 (interior_subset hI)⟩

private theorem doubleShift_subset_interior (K : CompactExhaustion X) (n : ℕ) :
    K.shiftr.shiftr n ⊆ interior (K.shiftr n) := by
  cases n with
  | zero => exact empty_subset _
  | succ n =>
    cases n with
    | zero => exact empty_subset _
    | succ n => exact K.subset_interior_succ n

theorem shell_subset_band (K : CompactExhaustion X) (n : ℕ) :
    shell K n ⊆ band K n :=
  fun _ hx => ⟨K.subset_interior_succ n hx.1,
    fun hl => hx.2 (doubleShift_subset_interior K n hl)⟩

theorem shell_compact (K : CompactExhaustion X) (n : ℕ) : IsCompact (shell K n) :=
  (K.isCompact n).diff isOpen_interior

omit [TopologicalSpace X] in
private theorem two_le_cases {j n : ℕ} (h : j+2 ≤ n) :
    ∃ m : ℕ, n = m+2 ∧ j ≤ m := by
  refine ⟨n-2,?_⟩
  omega

theorem notMem_band_tail (K : CompactExhaustion X) {x : X} {j n : ℕ}
    (hx : x ∈ K j) (hn : j+2 ≤ n) : x ∉ band K n := by
  obtain ⟨m,rfl,hm⟩ := two_le_cases hn
  intro h
  exact h.2 (K.subset hm hx)

variable [T2Space X]

theorem band_open (K : CompactExhaustion X) (n : ℕ) : IsOpen (band K n) :=
  isOpen_interior.sdiff (K.shiftr.shiftr.isCompact n).isClosed

end Shells

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [T2Space M]

local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)

private structure ShellChartData (K : CompactExhaustion M) (n : ℕ) where
  chosen : Finset (↥(shell K n))
  chart : ↥(shell K n) → ChartWeight (E := E) (band K n)
  cover : ∀ q ∈ shell K n, ∃ i ∈ chosen,
    q ∈ (chartAt E (chart i).center).source ∧ (chart i).weight q = 1

private def chooseShellCharts (K : CompactExhaustion M) (n : ℕ) :
    ShellChartData (E := E) K n := by
  classical
  have h (q : ↥(shell K n)) : ∃ A : ChartWeight (E := E) (band K n),
      ∃ V : Set M, IsOpen V ∧ (q : M) ∈ V ∧
        ∀ z ∈ V, z ∈ (chartAt E A.center).source ∧ A.weight z = 1 :=
    exists_chartWeight (band_open K n) (shell_subset_band K n q.property)
  choose A V hOpen hSelf hV using h
  have hcover : shell K n ⊆ ⋃ q : ↥(shell K n), V q :=
    fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hSelf ⟨x,hx⟩⟩
  have hex := (shell_compact K n).elim_finite_subcover V hOpen hcover
  let s := Classical.choose hex
  refine ⟨s,A,?_⟩
  intro q hq
  have hUnion := Classical.choose_spec hex hq
  obtain ⟨i,hi⟩ := mem_iUnion.mp hUnion
  obtain ⟨his,hqV⟩ := mem_iUnion.mp hi
  exact ⟨i,his,hV i q hqV⟩

variable [IsManifold 𝓘(ℝ,E) ∞ M]

def shellBilin (K : CompactExhaustion M) (n : ℕ) (q : M) :
    LinearMap.BilinForm ℝ (TangentSpace IE q) :=
  let L := chooseShellCharts (E := E) K n
  ∑ i ∈ L.chosen, (L.chart i).bilin q

private theorem shellBilin_apply (K : CompactExhaustion M) (n : ℕ) (q : M)
    (u v : TangentSpace IE q) :
    shellBilin K n q u v =
      let L := chooseShellCharts (E := E) K n
      ∑ i ∈ L.chosen, (L.chart i).bilin q u v := by
  simp only [shellBilin,LinearMap.sum_apply]

theorem shellBilin_symm (K : CompactExhaustion M) (n : ℕ) (q : M)
    (u v : TangentSpace IE q) : shellBilin K n q u v = shellBilin K n q v u := by
  rw [shellBilin_apply,shellBilin_apply]
  exact Finset.sum_congr rfl (fun i _ => ChartWeight.bilin_symm _ q u v)

theorem shellBilin_nonneg (K : CompactExhaustion M) (n : ℕ) (q : M)
    (u : TangentSpace IE q) : 0 ≤ shellBilin K n q u u := by
  rw [shellBilin_apply]
  exact Finset.sum_nonneg (fun i _ => ChartWeight.bilin_diag_nonneg _ q u)

theorem shellBilin_pos (K : CompactExhaustion M) {n : ℕ} {q : M}
    (hq : q ∈ shell K n) (u : TangentSpace IE q) (hu : u ≠ 0) :
    0 < shellBilin K n q u u := by
  let L := chooseShellCharts (E := E) K n
  obtain ⟨i,his,hSrc,hOne⟩ := L.cover q hq
  have hPos : 0 < (L.chart i).weight q := by rw [hOne]; exact zero_lt_one
  rw [shellBilin_apply]
  exact Finset.sum_pos' (fun j _ => ChartWeight.bilin_diag_nonneg _ q u)
    ⟨i,his,ChartWeight.bilin_diag_pos _ q hSrc hPos u hu⟩

theorem shellBilin_zero_outside (K : CompactExhaustion M) (n : ℕ) (q : M)
    (hq : q ∉ band K n) : shellBilin (E := E) K n q = 0 := by
  unfold shellBilin
  exact Finset.sum_eq_zero (fun i _ => ChartWeight.bilin_outside _ q hq)

def exhaustionBilin (K : CompactExhaustion M) (q : M) :
    LinearMap.BilinForm ℝ (TangentSpace IE q) :=
  ∑ n ∈ Finset.range (K.find q + 2), shellBilin K n q

/-- For all points of one compact exhaustion set, a single finite
truncation gives the exact actual bilinear form. -/
theorem exhaustionBilin_eq_trunc (K : CompactExhaustion M) {j : ℕ} {q : M}
    (hq : q ∈ K j) :
    exhaustionBilin (E := E) K q = ∑ n ∈ Finset.range (j+2), shellBilin K n q := by
  have hfind := (K.mem_iff_find_le (x := q) (n := j)).mp hq
  unfold exhaustionBilin
  refine Finset.sum_subset (Finset.range_mono (Nat.add_le_add_right hfind 2)) ?_
  intro n _ hn
  have hn' : K.find q + 2 ≤ n := Nat.le_of_not_gt (fun h => hn (Finset.mem_range.mpr h))
  exact shellBilin_zero_outside K n q (notMem_band_tail K (K.mem_find q) hn')

private theorem exhaustionBilin_symm (K : CompactExhaustion M) (q : M)
    (u v : TangentSpace IE q) : exhaustionBilin K q u v = exhaustionBilin K q v u := by
  simp only [exhaustionBilin,LinearMap.sum_apply]
  exact Finset.sum_congr rfl (fun n _ => shellBilin_symm K n q u v)

private theorem exhaustionBilin_pos (K : CompactExhaustion M) (q : M)
    (u : TangentSpace IE q) (hu : u ≠ 0) : 0 < exhaustionBilin K q u u := by
  simp only [exhaustionBilin,LinearMap.sum_apply]
  have hi : K.find q ∈ Finset.range (K.find q + 2) := Finset.mem_range.mpr (by omega)
  exact Finset.sum_pos' (fun n _ => shellBilin_nonneg K n q u)
    ⟨K.find q,hi,shellBilin_pos K (mem_shell_find K q) u hu⟩

private theorem shellBilin_diagonal_smooth (K : CompactExhaustion M) (n : ℕ)
    (X : SmoothVectorField E M) :
    ContMDiff IE IR ∞ (fun q : M => shellBilin K n q (X.atPoint q) (X.atPoint q)) := by
  simp only [shellBilin_apply]
  exact contMDiff_finsetSum (fun i _ => ChartWeight.diagonal_smooth _ X)

private theorem exhaustionBilin_diagonal_smooth (K : CompactExhaustion M)
    (X : SmoothVectorField E M) :
    ContMDiff IE IR ∞ (fun q : M => exhaustionBilin K q (X.atPoint q) (X.atPoint q)) := by
  intro q
  let j := K.find q + 1
  have hq : q ∈ interior (K j) := K.subset_interior_succ _ (K.mem_find q)
  have htrunc : ContMDiff IE IR ∞
      (fun z : M => ∑ n ∈ Finset.range (j+2), shellBilin K n z (X.atPoint z) (X.atPoint z)) :=
    contMDiff_finsetSum (fun n _ => shellBilin_diagonal_smooth K n X)
  refine htrunc.contMDiffAt.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_interior.mem_nhds hq] with z hz
  rw [exhaustionBilin_eq_trunc K (interior_subset hz)]
  simp only [LinearMap.sum_apply]

/-- Construct a smooth positive metric for the actual globally defined
tangent fields, from any compact exhaustion. -/
def smoothMetricOfExhaustion (K : CompactExhaustion M) : SmoothRiemannianMetric E M where
  metric q := ⟨exhaustionBilin K q,exhaustionBilin_symm K q,exhaustionBilin_pos K q⟩
  smooth X := exhaustionBilin_diagonal_smooth K X

/-- The standard existence used in the original proof of Corollary 12.7.
The Hausdorff and second countable assumptions are the source's standing
manifold convention. No compatible complex structure is used to build it. -/
theorem smoothMetric_exists [SecondCountableTopology M] :
    Nonempty (SmoothRiemannianMetric E M) := by
  letI : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (H := E) (M := M)
  exact ⟨smoothMetricOfExhaustion (CompactExhaustion.choice M)⟩

end CannasHarness.Smooth.Ch13SmoothMetricExhaustion
