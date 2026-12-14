import Mathlib.Topology.Maps.Proper.Basic

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open Set Function Filter Topology
namespace CannasHarness.Chapter28CompactPhaseNeighborhoodExclusion

variable {G N : Type*} [TopologicalSpace G] [CompactSpace G] [TopologicalSpace N] [T2Space N]

/-- Exclude all outer phases simultaneously between two points of the
same actual small neighborhood. The outer-phase coincidence relation
has closed projection because its phase carrier is compact. -/
theorem exists_open_excluding_outer_phase_coincidences
    (A : G × N → N) (hA : Continuous A) (r : N)
    (U : Set G) (hU : IsOpen U) (hNo : ∀ a ∉ U, A (a,r) ≠ r) :
    ∃ W : Set N, IsOpen W ∧ r ∈ W ∧ ∀ a ∉ U, ∀ x ∈ W, ∀ y ∈ W, A (a,x) ≠ y := by
  let Q := Uᶜ
  letI : CompactSpace Q := isCompact_iff_compactSpace.mp hU.isClosed_compl.isCompact
  let k : Q × (N × N) → N := fun w => A ((w.1:G),w.2.1)
  let j : Q × (N × N) → N := fun w => w.2.2
  let Bad : Set (Q × (N × N)) := {w | k w = j w}
  let BadBase : Set (N × N) := Prod.snd '' Bad
  have hk : Continuous k := hA.comp ((continuous_subtype_val.comp continuous_fst).prodMk
    (continuous_fst.comp continuous_snd))
  have hj : Continuous j := continuous_snd.comp continuous_snd
  have hBad : IsClosed Bad := isClosed_eq hk hj
  have hBase : IsClosed BadBase := isClosedMap_snd_of_compactSpace _ hBad
  have hr : (r,r) ∈ BadBaseᶜ := by
    rintro ⟨⟨a,xy⟩,ha,he⟩
    change xy = (r,r) at he
    subst xy
    exact hNo (a:G) a.property ha
  obtain ⟨V,W,hV,hrV,hW,hrW,hSub⟩ := mem_nhds_prod_iff'.mp (hBase.isOpen_compl.mem_nhds hr)
  refine ⟨V ∩ W,hV.inter hW,⟨hrV,hrW⟩,?_⟩
  intro a ha x hx y hy hxy
  have hgood : (x,y) ∈ BadBaseᶜ := hSub ⟨hx.1,hy.2⟩
  exact hgood ⟨(⟨a,ha⟩,(x,y)),hxy,rfl⟩

#print axioms exists_open_excluding_outer_phase_coincidences
end CannasHarness.Chapter28CompactPhaseNeighborhoodExclusion
