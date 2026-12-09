import CannasHarness.CodexAIGCChapter30MetricStarRefinement
import CannasHarness.CodexAIGCChapter30CircleLocalGaugeLogs
import Mathlib.Topology.ShrinkingLemma
import Mathlib.Topology.Compactness.Paracompact

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Topology

namespace CannasHarness.Smooth.Ch30Chern

variable {B I : Type*} [TopologicalSpace B]

/-- A genuine locally finite shrinking subordinate to an open cover. -/
theorem exists_locallyFinite_shrinking [ParacompactSpace B] [NormalSpace B]
    (U : I → Set B) (ho : ∀ i, IsOpen (U i)) (hc : ⋃ i, U i = univ) :
    ∃ W : I → Set B, (∀ i, IsOpen (W i)) ∧ (⋃ i, W i = univ) ∧
      LocallyFinite W ∧ ∀ i, closure (W i) ⊆ U i := by
  obtain ⟨V, hVo, hVc, hVf, hVU⟩ := precise_refinement U ho hc
  obtain ⟨W, hWc, hWo, hWV⟩ :=
    exists_iUnion_eq_closure_subset hVo hVf.point_finite hVc
  have hsub (i : I) : W i ⊆ V i := subset_closure.trans (hWV i)
  exact ⟨W,hWo,hWc,hVf.subset hsub,fun i => (hWV i).trans (hVU i)⟩

/-- The open complement of all closures not incident at x. -/
def avoidsNonincident (W : I → Set B) (x : B) : Set B :=
  (⋃ i : {i // x ∉ closure (W i)}, closure (W i))ᶜ

theorem avoidsNonincident_open (W : I → Set B) (hf : LocallyFinite W) (x : B) :
    IsOpen (avoidsNonincident W x) :=
  ((hf.closure.comp_injective Subtype.val_injective).isClosed_iUnion
    (fun _ => isClosed_closure)).isOpen_compl

theorem mem_avoidsNonincident (W : I → Set B) (x : B) :
    x ∈ avoidsNonincident W x := by
  intro h
  obtain ⟨i, hi⟩ := mem_iUnion.mp h
  exact i.property hi

theorem incident_of_mem_avoidsNonincident (W : I → Set B) {x y : B} {i : I}
    (hy : y ∈ avoidsNonincident W x) (hyi : y ∈ W i) :
    x ∈ closure (W i) := by
  by_contra hi
  exact hy (mem_iUnion.mpr ⟨⟨i,hi⟩,subset_closure hyi⟩)

variable {D E F P : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [ChartedSpace D Circle]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace P] [ChartedSpace E P] [ChartedSpace F B]
  {act : SmoothAction D Circle E P} {π : P → B}

/-- All transitions of the labels incident at x have period-one logs on a
single open neighborhood of x, which also avoids the other closures. -/
theorem exists_open_simultaneousIncidentLogs
    (C : I → PrincipalChart (F := F) act π) (W : I → Set B)
    (hf : LocallyFinite W) (hsub : ∀ i, closure (W i) ⊆ (C i).patch) (x : B) :
    ∃ O : Set B, IsOpen O ∧ x ∈ O ∧ O ⊆ avoidsNonincident W x ∧
      ∀ i j, x ∈ closure (W i) → x ∈ closure (W j) →
        O ⊆ (C i).patch ∩ (C j).patch ∧
        ∃ f : B → ℝ, ContinuousOn f O ∧
          ∀ y ∈ O, Circle.exp (2*Real.pi*f y) = transition (C i) (C j) y := by
  classical
  let S := {i : I | x ∈ closure (W i)}
  have hfS : S.Finite := hf.closure.point_finite x
  letI : Finite S := hfS.to_subtype
  have hloc (ij : S × S) :=
    exists_periodOneLog_on_open_refinement
      ((C ij.1).open_patch.inter (C ij.2).open_patch) (transition (C ij.1) (C ij.2))
      (transition_contMDiffOn (C ij.1) (C ij.2)).continuousOn
      (show x ∈ (C ij.1).patch ∩ (C ij.2).patch from
        ⟨hsub ij.1 ij.1.property,hsub ij.2 ij.2.property⟩)
  choose T hTo hxT hT f hfT heT using hloc
  let O := avoidsNonincident W x ∩ ⋂ ij : S × S, T ij
  refine ⟨O,(avoidsNonincident_open W hf x).inter (isOpen_iInter_of_finite hTo),
    ⟨mem_avoidsNonincident W x,mem_iInter.mpr hxT⟩,inter_subset_left,?_⟩
  intro i j hi hj
  let ij : S × S := (⟨i,hi⟩,⟨j,hj⟩)
  have hs : O ⊆ T ij := fun y hy => mem_iInter.mp hy.2 ij
  exact ⟨hs.trans (hT ij), f ij, (hfT ij).mono hs, fun y hy => heT ij y (hs hy)⟩

section Metric

variable {B' I' D' E' F' P' : Type*}
  [PseudoMetricSpace B'] [ParacompactSpace B'] [NormalSpace B']
  [NormedAddCommGroup D'] [NormedSpace ℝ D'] [ChartedSpace D' Circle]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup F'] [NormedSpace ℝ F']
  [TopologicalSpace P'] [ChartedSpace E' P'] [ChartedSpace F' B']
  {act' : SmoothAction D' Circle E' P'} {π' : P' → B'}

/-- An actual point-indexed open refinement on which every restricted
transition, using the one chosen chart label at each point, has a
continuous period-one logarithm. -/
theorem exists_pointOpenCover_transitionLogs
    (C : I' → PrincipalChart (F := F') act' π')
    (hC : ∀ x, ∃ i, x ∈ (C i).patch) :
    ∃ V : PointOpenCover B', ∃ r : CechRefinement (chartPatches C) V.opens,
      ∀ y z, ∃ f : B' → ℝ, ContinuousOn f (V.opens y ∩ V.opens z) ∧
        ∀ w ∈ V.opens y ∩ V.opens z,
          Circle.exp (2*Real.pi*f w) = transition (C (r.index y)) (C (r.index z)) w := by
  classical
  have hc : (⋃ i, (C i).patch) = univ := by
    apply eq_univ_iff_forall.mpr
    intro x
    obtain ⟨i,hi⟩ := hC x
    exact mem_iUnion.mpr ⟨i,hi⟩
  obtain ⟨W,hWo,hW,hf,hsub⟩ := exists_locallyFinite_shrinking
    (fun i => (C i).patch) (fun i => (C i).open_patch) hc
  choose O hOo hxO hAvoid hLog using fun x =>
    exists_open_simultaneousIncidentLogs C W hf hsub x
  let U : B' × I' → Set B' := fun p => O p.1 ∩ W p.2
  have hU (x : B') : ∃ i, x ∈ U i := by
    have hx : x ∈ ⋃ i, W i := by rw [hW]; exact mem_univ _
    obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact ⟨(x,i),hxO x,hi⟩
  obtain ⟨V,_,hstar⟩ := exists_pointOpenCover_starRefinement U
    (fun i => (hOo i.1).inter (hWo i.2)) hU
  choose p hp using hstar
  have hself (y : B') : (V.opens y ∩ V.opens y).Nonempty :=
    ⟨y,V.mem_opens y,V.mem_opens y⟩
  have hw (y : B') : V.opens y ⊆ W (p y).2 := fun _ h => (hp y y (hself y) h).2
  let r : CechRefinement (chartPatches C) V.opens :=
    ⟨fun y => (p y).2, fun y _ h => hsub _ (subset_closure (hw y h))⟩
  refine ⟨V,r,fun y z => ?_⟩
  by_cases hz : (V.opens y ∩ V.opens z).Nonempty
  · obtain ⟨w,hwy,hwz⟩ := hz
    have hwo : w ∈ O (p y).1 := (hp y y (hself y) hwy).1
    have hwa := hAvoid (p y).1 hwo
    have hi := incident_of_mem_avoidsNonincident W hwa (hw y hwy)
    have hj := incident_of_mem_avoidsNonincident W hwa (hw z hwz)
    obtain ⟨_,f,hfO,he⟩ := hLog (p y).1 _ _ hi hj
    have hsubset : V.opens y ∩ V.opens z ⊆ O (p y).1 :=
      fun _ h => (hp y y (hself y) h.1).1
    exact ⟨f,hfO.mono hsubset,fun w h => he w (hsubset h)⟩
  · have he : V.opens y ∩ V.opens z = ∅ := not_nonempty_iff_eq_empty.mp hz
    exact ⟨fun _ => 0,continuousOn_const,by simp [he]⟩

#print axioms exists_pointOpenCover_transitionLogs

end Metric

#print axioms exists_locallyFinite_shrinking
#print axioms avoidsNonincident_open
#print axioms incident_of_mem_avoidsNonincident
#print axioms exists_open_simultaneousIncidentLogs

end CannasHarness.Smooth.Ch30Chern
