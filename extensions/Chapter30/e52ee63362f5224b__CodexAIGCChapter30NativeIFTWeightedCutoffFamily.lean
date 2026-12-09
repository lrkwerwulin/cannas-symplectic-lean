import CannasHarness.CodexAIGCChapter30NativeIFTWeightedCutoffStokes

/-! Construct the real compact scalar cutoff family directly in the
centered smooth equivariant weighted IFT charts, not in chartAt. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6200000

noncomputable section
open scoped ContDiff Manifold BigOperators Topology
open Module Set Filter MeasureTheory Metric
open CannasHarness.Smooth.Ch30CartanPrincipal
open CannasHarness.Smooth.NativeHigherWeight
open CannasHarness.Smooth.NativeCartanBoundary
open CannasHarness.Smooth.NativeOrientedIntegration
open CannasHarness.Smooth.NativeCutoffStokes

namespace CannasHarness.Smooth.NativeCartanExcision
open NativePositiveWeightedIFTChart

variable {E M ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] {a : NativeCircleAction E M} {p : ι → M}
  {m : ℕ} {b₀ : Basis (Fin (m+1) × Fin 2) ℝ E}

/-- The actual inverse image of the closed radius-two ball, restricted
to the chosen weighted chart whenever the ball lies in its target. -/
def iftWeightedCore {q : M} (C : NativePositiveWeightedIFTChart a q b₀) (ε : ℝ) : Set M :=
  C.chart.symm '' closedBall (0 : Model (m+1)) (2*ε)

variable {q : M}

def iftWeightedBump (C : NativePositiveWeightedIFTChart a q b₀) (ε : ℝ) (x : M) : ℝ := by
  classical
  exact if x ∈ C.chart.source then 1 - flatWeightedShellCutoff ε (C.chart x) else 0

theorem iftWeightedBump_in (C : NativePositiveWeightedIFTChart a q b₀) (ε : ℝ)
    {x : M} (hx : x ∈ C.chart.source) :
    iftWeightedBump C ε x = 1 - flatWeightedShellCutoff ε (C.chart x) := by
  classical
  exact if_pos hx

theorem iftWeightedBump_off (C : NativePositiveWeightedIFTChart a q b₀) (ε : ℝ)
    {x : M} (hx : x ∉ C.chart.source) : iftWeightedBump C ε x = 0 := by
  classical
  exact if_neg hx

theorem iftWeightedBump_zero_off_core (C : NativePositiveWeightedIFTChart a q b₀)
    {ε : ℝ} (hε : 0 < ε) {x : M} (hx : x ∉ iftWeightedCore C ε) :
    iftWeightedBump C ε x = 0 := by
  by_cases he : x ∈ C.chart.source
  · have hnorm : 2*ε ≤ ‖C.chart x‖ := by
      by_contra! h
      apply hx
      exact ⟨C.chart x, (by simpa only [mem_closedBall,dist_zero_right] using h.le),
        C.chart.left_inv he⟩
    rw [iftWeightedBump_in C ε he,flatWeightedShellCutoff_one hε _ hnorm,sub_self]
  · exact iftWeightedBump_off C ε he

theorem iftWeightedCore_subset (C : NativePositiveWeightedIFTChart a q b₀) {ε : ℝ}
    (hball : closedBall (0 : Model (m+1)) (2*ε) ⊆ C.chart.target) :
    iftWeightedCore C ε ⊆ C.chart.source := by
  rintro _ ⟨z,hz,rfl⟩
  exact C.chart.map_target (hball hz)

theorem iftWeightedCore_compact (C : NativePositiveWeightedIFTChart a q b₀) {ε : ℝ}
    (hball : closedBall (0 : Model (m+1)) (2*ε) ⊆ C.chart.target) :
    IsCompact (iftWeightedCore C ε) :=
  (isCompact_closedBall _ _).image_of_continuousOn (C.chart.continuousOn_symm.mono hball)

theorem iftWeightedBump_smooth (C : NativePositiveWeightedIFTChart a q b₀)
    {ε : ℝ} (hε : 0 < ε) [T2Space M]
    (hball : closedBall (0 : Model (m+1)) (2*ε) ⊆ C.chart.target) :
    ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (iftWeightedBump C ε) := by
  intro x
  by_cases hx : x ∈ C.chart.source
  · have H := (contMDiffOn_const (c := (1:ℝ))).sub
      ((flatWeightedShellCutoff_smooth ε).contMDiff.comp_contMDiffOn C.smooth)
    exact ((H.congr fun _ hy => iftWeightedBump_in C ε hy) x hx).contMDiffAt
      (C.chart.open_source.mem_nhds hx)
  · apply (contMDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    have hxc : x ∉ iftWeightedCore C ε := fun h => hx (iftWeightedCore_subset C hball h)
    filter_upwards [(iftWeightedCore_compact C hball).isClosed.isOpen_compl.mem_nhds hxc] with y hy
    exact iftWeightedBump_zero_off_core C hε hy

/-- Closed full scalar cutoffs for the genuinely computed weighted charts.
No global smoothness or Cartan closedness of any model form is requested. -/
structure IFTWeightedCutoffFamily (U : TopologicalSpace.Opens M)
    (C : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀) where
  χ : ℝ → M → ℝ
  smooth : ∀ ε, ContMDiff 𝓘(ℝ,E) 𝓘(ℝ,ℝ) ∞ (χ ε)
  support : ∀ ε, tsupport (χ ε) ⊆ U
  bounds : ∀ ε x, χ ε x ∈ Icc (0:ℝ) 1
  eventually_one : ∀ x ∈ U, ∀ᶠ ε : ℝ in 𝓝[>] 0, χ ε x = 1
  compatibility : ∀ᶠ ε : ℝ in 𝓝[>] 0,
    (∀ i, closedBall (0 : Model (m+1)) (2*ε) ⊆ (C i).chart.target) ∧
    (∀ i x, x ∈ (C i).chart.source → χ ε x = flatWeightedShellCutoff ε ((C i).chart x)) ∧
    (∀ x ∉ ⋃ i, iftWeightedCore (C i) ε, ∀ᶠ y in 𝓝 x, χ ε y = 1)

variable [T2Space M] [Fintype ι]

theorem iftWeightedCutoffFamily_exists (U : TopologicalSpace.Opens M)
    (C : ∀ i, NativePositiveWeightedIFTChart a (p i) b₀)
    (hfixed : (U : Set M)ᶜ = range p)
    (hdisj : Pairwise (fun i j => Disjoint (C i).chart.source (C j).chart.source)) :
    Nonempty (IFTWeightedCutoffFamily U C) := by
  classical
  have hRex (i : ι) : ∃ R : ℝ, 0 < R ∧
      closedBall (0 : Model (m+1)) R ⊆ (C i).chart.target := by
    have hz : (0 : Model (m+1)) ∈ (C i).chart.target :=
      (C i).center_zero ▸ (C i).chart.map_source (C i).center_mem
    obtain ⟨r,hr,hin⟩ := Metric.mem_nhds_iff.mp ((C i).chart.open_target.mem_nhds hz)
    refine ⟨r/2,div_pos hr (by norm_num),?_⟩
    intro z h
    apply hin
    exact mem_ball.mpr (lt_of_le_of_lt (mem_closedBall.mp h) (by linarith))
  choose R hR hRball using hRex
  let Good (ε : ℝ) := 0 < ε ∧ ∀ i, 2*ε ≤ R i
  let K (ε : ℝ) (i : ι) := iftWeightedCore (C i) ε
  let B (ε : ℝ) (i : ι) := iftWeightedBump (C i) ε
  let F (ε : ℝ) (x : M) := 1 - ∑ i, B ε i x
  let χ (ε : ℝ) : M → ℝ := if Good ε then F ε else fun _ => 0
  have hGood : ∀ᶠ ε : ℝ in 𝓝[>] 0, Good ε := by
    have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0:ℝ), 0 < ε := self_mem_nhdsWithin
    refine hpos.and ?_
    rw [Filter.eventually_all]
    intro i
    have h := div_pos (hR i) (by norm_num : (0:ℝ)<2)
    filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds h)] with ε he
    change ε < R i / 2 at he
    linarith
  have hball {ε : ℝ} (he : Good ε) (i : ι) :
      closedBall (0 : Model (m+1)) (2*ε) ⊆ (C i).chart.target :=
    (closedBall_subset_closedBall (he.2 i)).trans (hRball i)
  have hclosed {ε : ℝ} (he : Good ε) (i : ι) : IsClosed (K ε i) :=
    (iftWeightedCore_compact (C i) (hball he i)).isClosed
  have hBzero {ε : ℝ} (he : Good ε) (i : ι) {x : M} (hx : x ∉ K ε i) : B ε i x = 0 :=
    iftWeightedBump_zero_off_core (C i) he.1 hx
  have heq {ε : ℝ} (he : Good ε) (i : ι) (x : M) (hx : x ∈ (C i).chart.source) :
      χ ε x = flatWeightedShellCutoff ε ((C i).chart x) := by
    change (if Good ε then F ε else fun _ => 0) x = _
    rw [if_pos he]
    unfold F
    rw [Finset.sum_eq_single i]
    · rw [show B ε i x = _ from iftWeightedBump_in (C i) ε hx]
      ring
    · intro j _ hji
      exact hBzero he j fun h =>
        Set.disjoint_left.mp (hdisj hji) (iftWeightedCore_subset (C j) (hball he j) h) hx
    · simp
  have hoff {ε : ℝ} (he : Good ε) (x : M) (hx : x ∉ ⋃ i, K ε i) : χ ε x = 1 := by
    change (if Good ε then F ε else fun _ => 0) x = _
    rw [if_pos he]
    have hz : (∑ i, B ε i x) = 0 := Finset.sum_eq_zero fun i _ =>
      hBzero he i (fun h => hx (mem_iUnion.mpr ⟨i,h⟩))
    simp [F,hz]
  refine ⟨⟨χ,?_,?_,?_,?_,?_⟩⟩
  · intro ε
    change ContMDiff _ _ _ (if Good ε then F ε else fun _ => 0)
    by_cases he : Good ε
    · rw [if_pos he]
      exact (contMDiff_const (c := (1:ℝ))).sub (contMDiff_finsetSum fun i _ =>
        iftWeightedBump_smooth (C i) he.1 (hball he i))
    · rw [if_neg he]
      exact contMDiff_const
  · intro ε x hx
    by_contra hxU
    have hxR : x ∈ range p := hfixed ▸ (show x ∈ (U : Set M)ᶜ from hxU)
    obtain ⟨i,rfl⟩ := hxR
    by_cases he : Good ε
    · let N := (C i).chart.source ∩ {q | ‖(C i).chart q‖ < ε}
      have hopen : IsOpen N :=
        (continuous_norm.comp_continuousOn (C i).chart.continuousOn).isOpen_inter_preimage
          (C i).chart.open_source isOpen_Iio
      have hpN : p i ∈ N := by
        refine ⟨(C i).center_mem,?_⟩
        change ‖(C i).chart (p i)‖ < ε
        rw [(C i).center_zero,norm_zero]
        exact he.1
      have hsupport : Function.support (χ ε) ⊆ Nᶜ := by
        intro y hy hyN
        exact hy ((heq he i y hyN.1).trans (flatWeightedShellCutoff_zero he.1 _ hyN.2.le))
      exact (closure_minimal hsupport hopen.isClosed_compl hx) hpN
    · have hz : χ ε = 0 := by
        change (if Good ε then F ε else fun _ => 0) = _
        rw [if_neg he]
        rfl
      simp [hz] at hx
  · intro ε x
    by_cases he : Good ε
    · by_cases hx : x ∈ ⋃ i, (C i).chart.source
      · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
        rw [heq he i x hi]
        exact ⟨Real.smoothTransition.nonneg _,Real.smoothTransition.le_one _⟩
      · have hx' : x ∉ ⋃ i, K ε i := fun h => by
          obtain ⟨i,hi⟩ := mem_iUnion.mp h
          exact hx (mem_iUnion.mpr ⟨i,iftWeightedCore_subset (C i) (hball he i) hi⟩)
        rw [hoff he x hx']
        exact ⟨zero_le_one,le_rfl⟩
    · simp [χ,if_neg he]
  · intro x hx
    have hxp (i : ι) : x ≠ p i := by
      intro h
      have hs : p i ∈ (U : Set M)ᶜ := hfixed.symm ▸ mem_range_self i
      exact hs (show p i ∈ (U : Set M) from h ▸ hx)
    have hBsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ i, B ε i x = 0 := by
      rw [Filter.eventually_all]
      intro i
      let e := (C i).chart
      by_cases hxe : x ∈ e.source
      · have hn : e x ≠ 0 := fun h =>
          hxp i (e.injOn hxe (C i).center_mem (h.trans (C i).center_zero.symm))
        have hlt := div_pos (norm_pos_iff.mpr hn) (by norm_num : (0:ℝ)<2)
        filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)] with ε hε hsmall
        change ε < ‖e x‖ / 2 at hsmall
        change iftWeightedBump (C i) ε x = 0
        rw [iftWeightedBump_in (C i) ε hxe,flatWeightedShellCutoff_one (show 0 < ε from hε) _
          (by change 2*ε ≤ ‖e x‖; linarith),sub_self]
      · exact Eventually.of_forall fun ε => iftWeightedBump_off (C i) ε hxe
    filter_upwards [hGood,hBsmall] with ε he hz
    change (if Good ε then F ε else fun _ => 0) x = _
    rw [if_pos he]
    have hsum : (∑ i, B ε i x) = 0 := Finset.sum_eq_zero fun i _ => hz i
    simp [F,hsum]
  · filter_upwards [hGood] with ε he
    refine ⟨hball he,heq he,?_⟩
    intro x hx
    have H : IsClosed (⋃ i, K ε i) := isClosed_iUnion_of_finite (hclosed he)
    filter_upwards [H.isOpen_compl.mem_nhds hx] with y hy
    exact hoff he y hy

end CannasHarness.Smooth.NativeCartanExcision
