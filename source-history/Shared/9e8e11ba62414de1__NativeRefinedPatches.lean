import CannasHarness.NativeFiberBuffers

noncomputable section
open Filter Set Topology
namespace CannasHarness.NativeRefinedPatches
open NativeFiberOverlap NativeFiberBuffers

variable {X Y I : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A basis of open charts whose nonempty slices are path connected for
nearby values. The target neighborhood can depend on the chart. -/
def HasFiberChartBasis (f : X → Y) : Prop :=
  ∀ (x : X) (B : Set X), IsOpen B → x ∈ B →
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ U ⊆ B ∧
      ∀ᶠ z in 𝓝 (f x), (f ⁻¹' {z} ∩ U).Nonempty → IsPathConnected (f ⁻¹' {z} ∩ U)

theorem exists_refined_patch {f : X → Y} (hf : IsOpenMap f) (hB : HasFiberChartBasis f)
    {y : Y} {C B : Set X} (hK : IsCompact C) (hC : IsConnected C)
    (hCy : C ⊆ f ⁻¹' {y}) (hBo : IsOpen B) (hCB : C ⊆ B) :
    ∃ V : Set X, IsOpen V ∧ C ⊆ V ∧ V ⊆ B ∧
      ∀ᶠ z in 𝓝 y, IsPathConnected (f ⁻¹' {z} ∩ V) := by
  classical
  have hcharts (x : C) := hB x.val B hBo (hCB x.property)
  choose U hU hxU hUB hnear using hcharts
  have hcov : C ⊆ ⋃ x : C, U x := fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hxU ⟨x,hx⟩⟩
  obtain ⟨s,hs⟩ := hK.elim_finite_subcover U hU hcov
  let J := {x : C // x ∈ s}
  let D (i : J) := U i.val
  have hDc : C ⊆ ⋃ i, D i := by
    intro x hx
    obtain ⟨i,hi,hix⟩ := mem_iUnion₂.mp (hs hx)
    exact mem_iUnion.mpr ⟨⟨i,hi⟩,hix⟩
  have hDn (i : J) : (C ∩ D i).Nonempty := ⟨i.val.val,i.val.property,hxU i.val⟩
  haveI : Nonempty J := by
    obtain ⟨x,hx⟩ := hC.nonempty
    obtain ⟨i,_⟩ := mem_iUnion.mp (hDc hx)
    exact ⟨i⟩
  have hnear' (i : J) : ∀ᶠ z in 𝓝 y,
      (f ⁻¹' {z} ∩ D i).Nonempty → IsPathConnected (f ⁻¹' {z} ∩ D i) := by
    have he : f i.val.val = y := hCy i.val.property
    rw [← he]
    exact hnear i.val
  have hAll : ∀ᶠ z in 𝓝 y, ∀ i : J,
      (f ⁻¹' {z} ∩ D i).Nonempty → IsPathConnected (f ⁻¹' {z} ∩ D i) :=
    by simpa using (Filter.eventually_all_finite (Set.finite_univ : (Set.univ : Set J).Finite)).2 (fun i _ => hnear' i)
  have hp : ∀ᶠ z in 𝓝 y, ∀ i : J, IsPathConnected (f ⁻¹' {z} ∩ D i) := by
    filter_upwards [hAll,eventually_preserves_overlaps (y := y) hf
      (U := D) (fun i => hU i.val)] with z hz hzo i
    apply hz i
    have hdiag : Overlap (f ⁻¹' {y}) D i i := by
      obtain ⟨x,hx,hu⟩ := hDn i
      exact ⟨x,hCy hx,hu,hu⟩
    obtain ⟨x,hx,hu,_⟩ := hzo i i hdiag
    exact ⟨x,hx,hu⟩
  refine ⟨⋃ i, D i,isOpen_iUnion (fun i => hU i.val),hDc,?_,?_⟩
  · exact iUnion_subset fun i => hUB i.val
  · exact eventually_pathConnected_patch hf hCy hC.isPreconnected
      (fun i => hU i.val) hDc hDn hp

/-- Compact connected components of the central fiber give stable
connected components nearby, under the relative open-map hypothesis. -/
theorem stable_components_from_chart_basis [Finite I] [NormalSpace X]
    {f : X → Y} (hfo : IsOpenMap f) (hfc : IsClosedMap f) (hB : HasFiberChartBasis f)
    {y : Y} (C : I → Set X) (hK : ∀ i, IsCompact (C i)) (hC : ∀ i, IsConnected (C i))
    (hc : ∀ i, IsClosed (C i)) (hd : Pairwise fun i j => Disjoint (C i) (C j))
    (hCy : ∀ i, C i ⊆ f ⁻¹' {y}) (hCov : f ⁻¹' {y} ⊆ ⋃ i, C i) :
    ∃ V : I → Set X, (∀ i, IsOpen (V i)) ∧ (∀ i, C i ⊆ V i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∀ᶠ z in 𝓝 y, (f ⁻¹' {z} ⊆ ⋃ i, V i) ∧
        ∀ i, ∃ x : f ⁻¹' {z},
          connectedComponent x = (Subtype.val : (f ⁻¹' {z}) → X) ⁻¹' V i := by
  obtain ⟨B,hBo,hCB,hBd⟩ := exists_disjoint_open_buffers C hc hd
  have hex (i : I) := exists_refined_patch hfo hB (hK i) (hC i) (hCy i) (hBo i) (hCB i)
  choose V hVo hCV hVB hp using hex
  have hVd : Pairwise fun i j => Disjoint (V i) (V j) :=
    fun i j hij => (hBd hij).mono (hVB i) (hVB j)
  have hVcov : f ⁻¹' {y} ⊆ ⋃ i, V i := hCov.trans (iUnion_mono hCV)
  exact ⟨V,hVo,hCV,hVd,eventually_exact_components hfc hVo hVd hVcov
    (by simpa using (Filter.eventually_all_finite (Set.finite_univ : (Set.univ : Set I).Finite)).2 (fun i _ => hp i))⟩

/-- Apply the construction to the actual finite family of central
connected components, rather than a supplied enumeration. -/
theorem stable_actual_components [CompactSpace X] [T2Space X] [T2Space Y]
    (f : X → Y) (hf : Continuous f) (hfo : IsOpenMap f) (hB : HasFiberChartBasis f)
    (y : Y) :
    let F := f ⁻¹' {y}
    let I' := range (connectedComponent : F → Set F)
    ∃ V : I' → Set X, (∀ i, IsOpen (V i)) ∧
      (∀ i, (Subtype.val : F → X) '' i.val ⊆ V i) ∧
      Pairwise (fun i j => Disjoint (V i) (V j)) ∧
      ∀ᶠ z in 𝓝 y, (f ⁻¹' {z} ⊆ ⋃ i, V i) ∧
        ∀ i, ∃ x : f ⁻¹' {z},
          connectedComponent x = (Subtype.val : (f ⁻¹' {z}) → X) ⁻¹' V i := by
  dsimp only
  let F := f ⁻¹' {y}
  have hK : IsCompact F := (isClosed_singleton.preimage hf).isCompact
  have hSlices : NativeCompactFiberComponents.HasPathConnectedSlices F := by
    intro x hx
    obtain ⟨U,ho,hu,_,hp⟩ := hB x univ isOpen_univ (mem_univ _)
    have he : f x = y := hx
    rw [he] at hp
    exact ⟨U,ho,hu,(mem_of_mem_nhds hp) ⟨x,hx,hu⟩⟩
  haveI : CompactSpace F := isCompact_iff_compactSpace.mp hK
  let I' := range (connectedComponent : F → Set F)
  haveI : Finite I' :=
    (NativeCompactFiberComponents.finite_connectedComponents_of_isCompact hK hSlices).to_subtype
  let C (i : I') := (Subtype.val : F → X) '' i.val
  have hC (i : I') : IsConnected (C i) := by
    obtain ⟨x,hx⟩ := i.property
    have hi : i.val = connectedComponent x := hx.symm
    change IsConnected ((Subtype.val : F → X) '' i.val)
    rw [hi]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hCK (i : I') : IsCompact (C i) := by
    obtain ⟨x,hx⟩ := i.property
    have hi : i.val = connectedComponent x := hx.symm
    change IsCompact ((Subtype.val : F → X) '' i.val)
    rw [hi]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hCd : Pairwise fun i j : I' => Disjoint (C i) (C j) := by
    intro i j hij
    obtain ⟨x,hx⟩ := i.property
    obtain ⟨z,hz⟩ := j.property
    have hne : connectedComponent x ≠ connectedComponent z :=
      fun h => hij (Subtype.ext (hx.symm.trans (h.trans hz)))
    change Disjoint ((Subtype.val : F → X) '' i.val) ((Subtype.val : F → X) '' j.val)
    rw [← hx, ← hz]
    exact Set.disjoint_image_of_injective Subtype.val_injective (connectedComponent_disjoint hne)
  have hCy (i : I') : C i ⊆ F := by
    rintro _ ⟨x,_,rfl⟩
    exact x.property
  have hCov : F ⊆ ⋃ i, C i := by
    intro x hx
    let a : F := ⟨x,hx⟩
    exact mem_iUnion.mpr ⟨⟨connectedComponent a,⟨a,rfl⟩⟩,a,mem_connectedComponent,rfl⟩
  exact stable_components_from_chart_basis hfo
    (NativeCompactFiberComponents.compact_source_map_closed f hf) hB C hCK hC
    (fun i => (hCK i).isClosed) hCd hCy hCov

end CannasHarness.NativeRefinedPatches
