import CannasHarness.CodexAIGCChapter27ActualComponentSideGluing
import CannasHarness.CodexAIGCChapter27UniformAbsentGroupSide

set_option autoImplicit false
set_option warningAsError true
open Set TopologicalSpace
open scoped Function

namespace CannasHarness.Smooth.Ch27CriticalHeight

variable {X κ : Type*} [TopologicalSpace X]

/-- Primary chart group associated to a central component. -/
def chartGroupOnLevel (U : κ → Opens X) (I : Finset κ) : Set X :=
  ⋃ j ∈ I, (U j : Set X)

theorem chartGroupOnLevel_open (U : κ → Opens X) (I : Finset κ) :
    IsOpen (chartGroupOnLevel U I) :=
  isOpen_iUnion fun j ↦ isOpen_iUnion fun _ : j ∈ I ↦ (U j).isOpen

theorem ball_inter_heightSide_subset_signedBand {c δ : ℝ} (right : Bool) :
    Metric.ball c δ ∩ heightSide c right ⊆ signedBand c δ right := by
  intro t ht
  have ha := abs_lt.mp (show |t - c| < δ from Real.dist_eq t c ▸ Metric.mem_ball.mp ht.1)
  cases right
  · exact ⟨by linarith only [ha.1], ht.2⟩
  · exact ⟨ht.2, by linarith only [ha.2]⟩

/-- A central component's side is either uniformly empty or connected
on a sufficiently short band, if its chart slices on that side are
connected when present. The side classification is intrinsic. -/
theorem actual_component_side_window [CompactSpace X] {h : X → ℝ} (hh : Continuous h) {c : ℝ}
    (U : κ → Opens X) (I : ConnectedComponents (CentralFiber h c) → Finset κ)
    (H : HasSideClassifyingCover h c)
    (hcover : ∀ a, ambientCentralComponent h c a ⊆ chartGroupOnLevel U (I a))
    (hmeets : ∀ a j, j ∈ I a →
      (ambientCentralComponent h c a ∩ (U j : Set X)).Nonempty)
    (hsep : Pairwise (Disjoint on (fun a ↦ chartGroupOnLevel U (I a))))
    (hcentral : h ⁻¹' {c} ⊆ ⋃ a, chartGroupOnLevel U (I a))
    (a : ConnectedComponents (CentralFiber h c)) (right : Bool)
    (classify : ∀ x : CentralFiber h c, SidePresent h x.val right ∨ SideAbsent h x.val right)
    (hslices : (∃ x : CentralFiber h c, ConnectedComponents.mk x = a ∧ SidePresent h x.val right) →
      ∃ ε > 0, ∀ t ∈ signedBand c ε right, ∀ j ∈ I a,
        IsConnected (chartFiberSlice (h := h) (U j) t)) :
    ∃ J : Set ℝ, IsOpen J ∧ c ∈ J ∧ ∀ t ∈ J ∩ heightSide c right,
      IsPreconnected (chartGroupOnLevel U (I a) ∩ h ⁻¹' {t}) ∧
      ((chartGroupOnLevel U (I a) ∩ h ⁻¹' {t}).Nonempty ↔
        ∃ x : CentralFiber h c, ConnectedComponents.mk x = a ∧ SidePresent h x.val right) := by
  classical
  let P := ∃ x : CentralFiber h c, ConnectedComponents.mk x = a ∧ SidePresent h x.val right
  by_cases hp : P
  · obtain ⟨x, hx, hxside⟩ := hp
    obtain ⟨ε, hε, ht⟩ := hslices ⟨x, hx, hxside⟩
    obtain ⟨δ, hδ, hg⟩ := glue_actual_component_on_present_side U (I a) H a
      (hcover a) (hmeets a) x hx right hxside ε hε ht
    refine ⟨Metric.ball c δ, Metric.isOpen_ball, Metric.mem_ball_self hδ, ?_⟩
    intro t ht'
    have hconn := hg t (ball_inter_heightSide_subset_signedBand right ht')
    exact ⟨hconn.isPreconnected, ⟨fun _ ↦ ⟨x, hx, hxside⟩, fun _ ↦ hconn.nonempty⟩⟩
  · have habs : ∀ z ∈ chartGroupOnLevel U (I a) ∩ h ⁻¹' {c}, SideAbsent h z right := by
      intro z hz
      let x : CentralFiber h c := ⟨z, hz.2⟩
      let b := ConnectedComponents.mk x
      have hzb : z ∈ chartGroupOnLevel U (I b) := hcover b ⟨x, rfl, rfl⟩
      have hab : a = b := by
        by_contra ne
        exact Set.disjoint_left.mp (hsep ne) hz.1 hzb
      exact (classify x).resolve_left (fun hside ↦ hp ⟨x, hab.symm, hside⟩)
    obtain ⟨J, hJ, hc, he⟩ := nearby_group_empty_on_absent_side h hh c
      (fun b ↦ chartGroupOnLevel U (I b)) (fun b ↦ chartGroupOnLevel_open U (I b))
      hsep hcentral a right habs
    refine ⟨J, hJ, hc, ?_⟩
    intro t ht
    rw [he t ht]
    exact ⟨isPreconnected_empty, ⟨fun hn ↦ (not_nonempty_empty hn).elim,
      fun h' ↦ (hp h').elim⟩⟩

end CannasHarness.Smooth.Ch27CriticalHeight
