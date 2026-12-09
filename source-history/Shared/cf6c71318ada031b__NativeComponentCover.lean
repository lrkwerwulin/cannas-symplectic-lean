import CannasHarness.NativeComponentSheets
import Mathlib.Topology.Covering.Basic

noncomputable section
open Set Topology
namespace CannasHarness.NativeComponentCover
open NativeRefinedPatches NativeComponentSheets
variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

omit [TopologicalSpace Y] in
theorem project_continuous (f : X → Y) : Continuous (project f) :=
  continuous_def.mpr fun _ h => isOpen_coinduced.mp h

theorem base_isOpenMap {f : X → Y} (hf : IsOpenMap f) : IsOpenMap (base f) := by
  intro S hS
  have he : base f '' S = f '' (project f ⁻¹' S) := by
    ext x
    constructor
    · rintro ⟨s,hs,rfl⟩
      obtain ⟨v,rfl⟩ := project_surjective f s
      exact ⟨v,hs,rfl⟩
    · rintro ⟨v,hv,rfl⟩
      exact ⟨project f v,hv,rfl⟩
  rw [he]
  exact hf _ (isOpen_coinduced.mp hS)

theorem components_t2 [CompactSpace X] [T2Space X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (ho : IsOpenMap f) (hB : HasFiberChartBasis f) :
    T2Space (Components f) := by
  constructor
  intro a b hab
  by_cases h : base f a = base f b
  · obtain ⟨W,hy,_,S,hd,hS,hh⟩ := local_sheets hf ho hB (base f a)
    have ha : a ∈ ⋃ i, S i := by rw [hS]; exact hy
    have hb : b ∈ ⋃ i, S i := by rw [hS]; change base f b ∈ W; rwa [← h]
    obtain ⟨i,hi⟩ := mem_iUnion.mp ha
    obtain ⟨j,hj⟩ := mem_iUnion.mp hb
    have hij : i ≠ j := by
      intro e
      subst j
      exact hab ((hh i).2.1.injOn hi hj h)
    exact ⟨S i,S j,(hh i).1,(hh j).1,hi,hj,hd hij⟩
  · obtain ⟨U,V,hU,hV,ha,hb,hd⟩ := t2_separation h
    exact ⟨base f ⁻¹' U,base f ⁻¹' V,hU.preimage (base_continuous hf),
      hV.preimage (base_continuous hf),ha,hb,hd.preimage _⟩

theorem base_local_chart [CompactSpace X] [T2Space X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (ho : IsOpenMap f) (hB : HasFiberChartBasis f)
    (a : Components f) :
    ∃ P : OpenPartialHomeomorph (Components f) Y, a ∈ P.source ∧ (P : Components f → Y) = base f := by
  obtain ⟨W,hy,_,S,_,hs,hh⟩ := local_sheets hf ho hB (base f a)
  have ha : a ∈ ⋃ i, S i := by rw [hs]; exact hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp ha
  letI : Nonempty (Components f) := ⟨a⟩
  let P := (hh i).2.1.toPartialEquiv (base f) (S i) W
  exact ⟨OpenPartialHomeomorph.ofContinuousOpen P (base_continuous hf).continuousOn
    (base_isOpenMap ho) (hh i).1,hi,rfl⟩

/-- With the relative openness and slice assumptions, the actual
component quotient is a Mathlib covering map. -/
theorem base_isCoveringMap [CompactSpace X] [T2Space X] [T2Space Y]
    {f : X → Y} (hf : Continuous f) (ho : IsOpenMap f) (hB : HasFiberChartBasis f) :
    IsCoveringMap (base f) := by
  letI := components_t2 hf ho hB
  letI : CompactSpace (Components f) := (project_surjective f).compactSpace (project_continuous f)
  intro y
  exact IsEvenlyCovered.of_openPartialHomeomorph (base_continuous hf)
    (fun a _ => base_local_chart hf ho hB a)

omit [TopologicalSpace Y] in
theorem connectedSpace_components [ConnectedSpace X] (f : X → Y) :
    ConnectedSpace (Components f) :=
  (project_surjective f).connectedSpace (project_continuous f)

omit [TopologicalSpace Y] in
/-- A one-sheet component quotient implies connectedness of each nonempty
fiber of the original map. -/
theorem isConnected_fiber_of_injective_base {f : X → Y}
    (h : Function.Injective (base f)) (y : Y) (hne : (f ⁻¹' {y}).Nonempty) :
    IsConnected (f ⁻¹' {y}) := by
  obtain ⟨x,hx⟩ := hne
  let a : f ⁻¹' {y} := ⟨x,hx⟩
  have he : connectedComponent a = univ := by
    apply eq_univ_of_forall
    intro b
    have hab : project f a.val = project f b.val := h (a.property.trans b.property.symm)
    rw [(project_eq_at a b).mp hab]
    exact mem_connectedComponent
  have hconn : IsConnected (univ : Set (f ⁻¹' {y})) := he ▸ isConnected_connectedComponent
  have hv := hconn.image Subtype.val continuous_subtype_val.continuousOn
  rwa [image_univ, Subtype.range_val] at hv

end CannasHarness.NativeComponentCover
