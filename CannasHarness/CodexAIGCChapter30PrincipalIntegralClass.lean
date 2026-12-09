import CannasHarness.CodexAIGCChapter30CircleStarTransitionLogs

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology

namespace CannasHarness.Smooth.Ch30Chern
section Restriction
variable {D E F P B G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [Group G] [TopologicalSpace G] [ChartedSpace D G]
  [TopologicalSpace P] [ChartedSpace E P] [TopologicalSpace B] [ChartedSpace F B]
  {act : SmoothAction D G E P} {π : P → B}

/-- Genuine restriction retaining the native chart and inverse functions. -/
def PrincipalChart.restrict (c : PrincipalChart (F := F) act π)
    {V : Set B} (hVo : IsOpen V) (hV : V ⊆ c.patch) :
    PrincipalChart (F := F) act π := by
  let U : Set P := π ⁻¹' V
  let T : Set (B × G) := V ×ˢ (univ : Set G)
  have hi : c.chart.IsImage U T := by
    intro p hp
    change (c.chart p).1 ∈ V ∧ (c.chart p).2 ∈ (univ : Set G) ↔ π p ∈ V
    simp [c.base p hp]
  have hs : IsOpen (c.chart.source ∩ U) :=
    hi.isOpen_iff.mpr (c.chart.open_target.inter (hVo.prod isOpen_univ))
  refine ⟨V,hVo,hi.restr hs,?_,?_,c.smooth.mono inter_subset_left,
    c.smooth_inv.mono inter_subset_left,?_,?_⟩
  · change c.chart.source ∩ U = π ⁻¹' V
    rw [c.source_eq, inter_eq_right.mpr (preimage_mono hV)]
  · change c.chart.target ∩ T = V ×ˢ (univ : Set G)
    rw [c.target_eq]
    exact inter_eq_right.mpr (fun _ hp => ⟨hV hp.1,hp.2⟩)
  · intro p hp
    exact c.base p hp.1
  · intro p hp g
    exact c.action p hp.1 g

@[simp] theorem PrincipalChart.restrict_section (c : PrincipalChart (F := F) act π)
    {V : Set B} (hVo : IsOpen V) (hV : V ⊆ c.patch) (x : B) :
    (c.restrict hVo hV).section x = c.section x := rfl

/-- In particular, every transition on the actual restricted double
overlap agrees with the native transition of the original charts. -/
@[simp] theorem transition_restrict
    (c d : PrincipalChart (F := F) act π)
    {V W : Set B} (hVo : IsOpen V) (hV : V ⊆ c.patch)
    (hWo : IsOpen W) (hW : W ⊆ d.patch) (x : B) :
    transition (c.restrict hVo hV) (d.restrict hWo hW) x = transition c d x := rfl

end Restriction
section Existence

variable {D E F P B : Type*}
  [PseudoMetricSpace B] [ParacompactSpace B] [NormalSpace B]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D Circle]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace E P] [ChartedSpace F B]
  {act : SmoothAction D Circle E P} {π : P → B}

/-- The star refinement supplies actual restricted principal charts
carrying simultaneous real lifts, without supplied good overlaps or logs. -/
theorem exists_principalChartCover_RealTransitionLifts
    (h : IsPrincipalBundle (F := F) act π) :
    ∃ C : B → PrincipalChart (F := F) act π,
      (∀ x, x ∈ (C x).patch) ∧ Nonempty (RealTransitionLifts C) := by
  classical
  choose C hC using principalChart_cover h
  obtain ⟨V,r,hl⟩ := exists_pointOpenCover_transitionLogs C (fun x => ⟨x,hC x⟩)
  let A (x : B) := (C (r.index x)).restrict (V.isOpen_opens x) (r.subset x)
  choose f hf he using hl
  refine ⟨A, V.mem_opens, ⟨⟨f,hf,?_⟩⟩⟩
  intro i j x hi hj
  exact he i j x ⟨hi,hj⟩

/-- The actual bundle supplies a unique integral direct-limit Čech
class without assuming a chart cover, good cover, or preexisting lifts. -/
theorem existsUnique_principalGlobalCechClass
    (h : IsPrincipalBundle (F := F) act π) :
    ∃! c : GlobalCechTwo B, ∃ (C : B → PrincipalChart (F := F) act π)
      (hC : ∀ x, x ∈ (C x).patch) (f : RealTransitionLifts C),
      principalGlobalCechClass h C hC f = c := by
  obtain ⟨C,hC,⟨f⟩⟩ := exists_principalChartCover_RealTransitionLifts h
  refine ⟨principalGlobalCechClass h C hC f, ⟨C,hC,f,rfl⟩, ?_⟩
  rintro _ ⟨C',hC',f',rfl⟩
  exact principalGlobalCechClass_eq h C' C hC' hC f' f

/-- The canonical integral Čech class of the actual principal circle
bundle in the period-one transition convention. -/
def principalFirstChernCechClass (h : IsPrincipalBundle (F := F) act π) :
    GlobalCechTwo B := Classical.choose (existsUnique_principalGlobalCechClass h)

theorem principalFirstChernCechClass_eq
    (h : IsPrincipalBundle (F := F) act π)
    (C : B → PrincipalChart (F := F) act π)
    (hC : ∀ x, x ∈ (C x).patch) (f : RealTransitionLifts C) :
    principalGlobalCechClass h C hC f = principalFirstChernCechClass h :=
  (Classical.choose_spec (existsUnique_principalGlobalCechClass h)).2 _ ⟨C,hC,f,rfl⟩

end Existence

#print axioms PrincipalChart.restrict
#print axioms PrincipalChart.restrict_section
#print axioms transition_restrict
#print axioms exists_principalChartCover_RealTransitionLifts
#print axioms existsUnique_principalGlobalCechClass
#print axioms principalFirstChernCechClass_eq
end CannasHarness.Smooth.Ch30Chern
