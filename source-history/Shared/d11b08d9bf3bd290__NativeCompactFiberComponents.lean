import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Separation.Hausdorff

noncomputable section
open Set Filter Topology

namespace CannasHarness.NativeCompactFiberComponents

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A fiber has source-open neighborhoods with path-connected slices. -/
def HasPathConnectedSlices (F : Set X) : Prop :=
  ∀ x ∈ F, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsPathConnected (F ∩ U)

theorem slice_subset_pathComponentIn {F U : Set X} {x : X}
    (hU : IsPathConnected (F ∩ U)) (hx : x ∈ F ∩ U) :
    F ∩ U ⊆ pathComponentIn F x := by
  intro y hy
  exact (hU.joinedIn x hx y hy).mono inter_subset_left

/-- A local slice fits inside the path component of its central fiber
point. Hence each actual fiber component is open and closed in the fiber. -/
theorem pathComponentIn_relativeClopen {F : Set X} (hF : HasPathConnectedSlices F)
    (x : X) : IsClopen ((Subtype.val : F → X) ⁻¹' pathComponentIn F x) := by
  have h : ∀ y : F, ∃ U : Set F, IsOpen U ∧ y ∈ U ∧
      ∀ z ∈ U, z.val ∈ pathComponentIn F y.val := by
    intro y
    obtain ⟨U,hO,hy,hC⟩ := hF y.val y.property
    exact ⟨Subtype.val ⁻¹' U,hO.preimage continuous_subtype_val,hy,
      fun z hz => slice_subset_pathComponentIn hC ⟨y.property,hy⟩ ⟨z.property,hz⟩⟩
  constructor
  · apply isOpen_compl_iff.mp
    apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨U,hU,hyU,hsub⟩ := h y
    refine mem_of_superset (hU.mem_nhds hyU) (fun z hz hz' => hy ?_)
    exact (show JoinedIn F x z.val from hz').trans (hsub z hz).symm
  · apply isOpen_iff_mem_nhds.mpr
    intro y hy
    obtain ⟨U,hU,hyU,hsub⟩ := h y
    refine mem_of_superset (hU.mem_nhds hyU) (fun z hz => ?_)
    exact (pathComponentIn_congr hy) ▸ hsub z hz

/-- Finite many actual path components in a compact fiber with local
path-connected slices, witnessed by representatives of a finite subcover. -/
theorem finite_pathComponentsIn_of_isCompact {F : Set X} (hK : IsCompact F)
    (hF : HasPathConnectedSlices F) :
    (range (fun x : F => pathComponentIn F x.val)).Finite := by
  have hex (x : F) := hF x.val x.property
  choose U hU hmem hp using hex
  have hcov : F ⊆ ⋃ x : F, U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hmem ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU hcov
  refine (s.finite_toSet.image (fun x : F => pathComponentIn F x.val)).subset ?_
  rintro _ ⟨x,rfl⟩
  obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hs x.property)
  have hj : x.val ∈ pathComponentIn F y.val :=
    slice_subset_pathComponentIn (hp y) ⟨y.property,hmem y⟩ ⟨x.property,hxy⟩
  exact ⟨y,hy,(pathComponentIn_congr hj).symm⟩

/-- Openness of fiber path components makes them genuine connected
components: all connected subsets meeting one are contained in it. -/
theorem pathComponentIn_eq_connectedComponent_subtype {F : Set X}
    (hF : HasPathConnectedSlices F) (x : F) :
    (Subtype.val : F → X) ⁻¹' pathComponentIn F x.val = connectedComponent x := by
  ext z
  constructor
  · intro hz
    exact pathComponent_subset_component x ((joinedIn_iff_joined x.property z.property).mp hz)
  · intro hz
    exact (pathComponentIn_relativeClopen hF x.val).connectedComponent_subset
      (mem_pathComponentIn_self x.property) hz

theorem finite_connectedComponents_of_isCompact {F : Set X} (hK : IsCompact F)
    (hF : HasPathConnectedSlices F) :
    (range (connectedComponent : F → Set F)).Finite := by
  refine ((finite_pathComponentsIn_of_isCompact hK hF).image
    (fun U : Set X => (Subtype.val : F → X) ⁻¹' U)).subset ?_
  rintro _ ⟨x,rfl⟩
  exact ⟨pathComponentIn F x.val,⟨x,rfl⟩,
    pathComponentIn_eq_connectedComponent_subtype hF x⟩

/-- A closed map prevents spillover outside a chosen open neighborhood
of a whole fiber, after shrinking the target about its central value. -/
theorem exists_open_target_preimage_subset (f : X → Y) (hf : IsClosedMap f)
    (y : Y) (U : Set X) (hU : IsOpen U) (h : f ⁻¹' {y} ⊆ U) :
    ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ f ⁻¹' W ⊆ U := by
  refine ⟨(f '' Uᶜ)ᶜ,(hf _ hU.isClosed_compl).isOpen_compl,?_,?_⟩
  · rintro ⟨x,hx,rfl⟩
    exact hx (h (by simp))
  · intro x hx
    by_contra hn
    exact hx ⟨x,hn,rfl⟩

theorem compact_source_map_closed [CompactSpace X] [T2Space Y]
    (f : X → Y) (hf : Continuous f) : IsClosedMap f :=
  fun _ h => (h.isCompact.image hf).isClosed

/-- In a compact source, a finite open cover of a fiber covers every
nearby fiber, uniformly. -/
theorem finite_open_fiber_cover_persists [CompactSpace X] [T2Space Y]
    {ι : Type*} (f : X → Y) (hf : Continuous f) (y : Y) (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (h : f ⁻¹' {y} ⊆ ⋃ i, U i) :
    ∃ s : Finset ι, ∃ W : Set Y, IsOpen W ∧ y ∈ W ∧ f ⁻¹' W ⊆ ⋃ i ∈ s, U i := by
  have hK : IsCompact (f ⁻¹' {y}) := (isClosed_singleton.preimage hf).isCompact
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU h
  obtain ⟨W,hW,hy,hsub⟩ := exists_open_target_preimage_subset f (compact_source_map_closed f hf)
    y (⋃ i ∈ s,U i) (isOpen_iUnion fun i => isOpen_iUnion fun _ => hU i) hs
  exact ⟨s,W,hW,hy,hsub⟩

end CannasHarness.NativeCompactFiberComponents
