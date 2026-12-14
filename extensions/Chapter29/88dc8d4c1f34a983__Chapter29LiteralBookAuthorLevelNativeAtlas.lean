import CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts
import Mathlib.Geometry.Manifold.ContMDiff.Atlas

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1800000
noncomputable section

open Set Function Filter Topology Complex
open scoped ContDiff Manifold
namespace CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
open CannasHarness.Chapter29LiteralBookAuthorLevelSphere
open CannasHarness.Chapter29LiteralBookSphereNativePhase
open CannasHarness.Chapter29LiteralBookAuthorLevelPhaseRatio
open CannasHarness.Chapter29LiteralBookAuthorLevelAmbientCharts

abbrev BookAuthorLevelModel := ℝ × ℂ
local notation "IZ" => 𝓘(ℝ,BookAuthorLevelModel)
local notation "IW" => 𝓘(ℝ,C2)

theorem bookLevelActualChart_cover (w : BookAuthorIntervalLevel) :
    ∃ i : Bool × Bool, w ∈ (bookLevelActualChart i.1 i.2).source := by
  obtain ⟨b,hb⟩ : ∃ b : Bool, w ∈ bookLevelWindow b := by
    rcases bookLevelWindow_cover w with hn|hs
    · exact ⟨false,hn⟩
    · exact ⟨true,hs⟩
  rcases bookPhaseClockChart_cover (bookUnitize (w.val (bookLevelBase b))) with h|h
  · exact ⟨(b,false),(bookLevelActualChart_source b false w).mpr ⟨hb,h⟩⟩
  · exact ⟨(b,true),(bookLevelActualChart_source b true w).mpr ⟨hb,h⟩⟩

/-- Changes between all four actual real charts are smooth on their
true overlaps. No manifold structure on the source is used yet. -/
theorem bookLevelActualChart_transition (b k c l : Bool) :
    ContDiffOn ℝ ∞ ((bookLevelActualChart b k).symm.trans (bookLevelActualChart c l))
      ((bookLevelActualChart b k).symm.trans (bookLevelActualChart c l)).source := by
  intro x hx
  let p := bookLevelActualChart b k
  let q := bookLevelActualChart c l
  have hs : p.symm x ∈ q.source := by
    change x ∈ (p.symm.trans q).source at hx
    rw [OpenPartialHomeomorph.trans_source] at hx
    exact hx.2
  obtain ⟨hw,hv⟩ := (bookLevelActualChart_source c l (p.symm x)).mp hs
  change (p.symm x).val (bookLevelBase c) ≠ 0 at hw
  rw [show (p.symm x).val = bookLevelAmbientParameter b k x from bookLevelActualChart_symm_val b k x] at hw hv
  have H := (bookLevelAmbientClockRatio_contDiffAt c l _ hw hv).comp x
    (bookLevelAmbientParameter_contDiff b k).contDiffAt
  exact H.contDiffWithinAt

/-- The original moment zero-level subtype keeps its inherited
topology: the atlas consists of the literal phase×ratio charts. -/
@[implicit_reducible]
def bookAuthorLevelChartedSpace : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := by
  classical
  let i := fun w : BookAuthorIntervalLevel => Classical.choose (bookLevelActualChart_cover w)
  exact {
    atlas := {e | ∃ b k : Bool, e = bookLevelActualChart b k}
    chartAt := fun w => bookLevelActualChart (i w).1 (i w).2
    mem_chart_source := fun w => Classical.choose_spec (bookLevelActualChart_cover w)
    chart_mem_atlas := fun w => ⟨(i w).1,(i w).2,rfl⟩
  }

theorem bookAuthorLevel_isManifold :
    letI := bookAuthorLevelChartedSpace
    IsManifold IZ ∞ BookAuthorIntervalLevel := by
  letI := bookAuthorLevelChartedSpace
  apply isManifold_of_contDiffOn
  intro p q hp hq
  change ∃ b k : Bool, p = bookLevelActualChart b k at hp
  change ∃ c l : Bool, q = bookLevelActualChart c l at hq
  obtain ⟨b,k,rfl⟩ := hp
  obtain ⟨c,l,rfl⟩ := hq
  simpa only [modelWithCornersSelf_coe,modelWithCornersSelf_coe_symm,Function.id_comp,
    Function.comp_id,Set.range_id,Set.inter_univ,Set.preimage_id_eq,id_eq]
    using bookLevelActualChart_transition b k c l

local instance : ChartedSpace BookAuthorLevelModel BookAuthorIntervalLevel := bookAuthorLevelChartedSpace
local instance : IsManifold IZ ∞ BookAuthorIntervalLevel := bookAuthorLevel_isManifold

theorem bookLevelActualChart_mem_atlas (b k : Bool) :
    bookLevelActualChart b k ∈ atlas BookAuthorLevelModel BookAuthorIntervalLevel :=
  ⟨b,k,rfl⟩

theorem bookAuthorLevel_inclusion_contMDiff :
    ContMDiff IZ IW ∞ (Subtype.val : BookAuthorIntervalLevel → C2) := by
  intro w
  obtain ⟨i,hi⟩ := bookLevelActualChart_cover w
  have he := IsManifold.subset_maximalAtlas (I := IZ)
    (n := ∞) (bookLevelActualChart_mem_atlas i.1 i.2)
  have hf := IsManifold.chart_mem_maximalAtlas (I := IW) (n := ∞) w.val
  apply contMDiffWithinAt_univ.mp
  refine (contMDiffWithinAt_iff_of_mem_maximalAtlas he hf hi (mem_chart_source C2 w.val)).mpr
    ⟨continuous_subtype_val.continuousWithinAt,?_⟩
  exact (bookLevelAmbientParameter_contDiff i.1 i.2).contDiffAt.contDiffWithinAt

/-- Smooth lifting into the literal zero level is equivalent to smoothness
of its ambient value, using the displayed atlas rather than an assumed
embedded-submanifold API. -/
theorem bookAuthorLevel_corestrict_contMDiffAt {E H M : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    [TopologicalSpace M] [ChartedSpace H M] (I : ModelWithCorners ℝ E H)
    (f : M → BookAuthorIntervalLevel) (x : M) :
    ContMDiffAt I IZ ∞ f x ↔ ContMDiffAt I IW ∞ (fun y => (f y).val) x := by
  constructor
  · exact fun h => bookAuthorLevel_inclusion_contMDiff.contMDiffAt.comp x h
  intro h
  obtain ⟨⟨b,k⟩,hw⟩ := bookLevelActualChart_cover (f x)
  let e := bookLevelActualChart b k
  obtain ⟨h₀,h₁⟩ := (bookLevelActualChart_source b k (f x)).mp hw
  change (f x).val (bookLevelBase b) ≠ 0 at h₀
  have hg : ContMDiffAt I IZ ∞ (fun y => bookLevelAmbientClockRatio b k (f y).val) x :=
    (bookLevelAmbientClockRatio_contDiffAt b k _ h₀ h₁).contMDiffAt.comp x h
  have hm := IsManifold.subset_maximalAtlas (I := IZ)
    (n := ∞) (bookLevelActualChart_mem_atlas b k)
  have hr : ContMDiffAt IZ IZ ∞ e.symm (e (f x)) :=
    contMDiffAt_symm_of_mem_maximalAtlas hm (e.map_source hw)
  have hc : ContinuousAt f x := tendsto_subtype_rng.mpr h.continuousAt
  apply (hr.comp x hg).congr_of_eventuallyEq
  filter_upwards [hc.eventually (e.open_source.mem_nhds hw)] with y hy
  exact (e.left_inv hy).symm

#print axioms bookLevelActualChart_cover
#print axioms bookLevelActualChart_transition
#print axioms bookAuthorLevelChartedSpace
#print axioms bookAuthorLevel_isManifold
#print axioms bookLevelActualChart_mem_atlas
#print axioms bookAuthorLevel_inclusion_contMDiff
#print axioms bookAuthorLevel_corestrict_contMDiffAt
end CannasHarness.Chapter29LiteralBookAuthorLevelNativeAtlas
