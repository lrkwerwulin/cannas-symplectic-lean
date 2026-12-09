import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Connected.Basic

open Set
open scoped Topology

namespace CannasHarness.Chapter27CompactLevelBand

variable {M : Type*} [TopologicalSpace M]

/-- In a compact slab, an open neighborhood of the entire middle level
contains all points at sufficiently nearby heights. -/
theorem compactSlab_shrink_into_open (H : M → ℝ) (hH : Continuous H)
    (c r : ℝ) (hr : 0 < r) (hSlab : IsCompact (H ⁻¹' Icc (c-r) (c+r)))
    (W : Set M) (hW : IsOpen W) (hF : H ⁻¹' {c} ⊆ W) :
    ∃ d : ℝ, 0 < d ∧ d ≤ r ∧ H ⁻¹' Ioo (c-d) (c+d) ⊆ W := by
  let S := H ⁻¹' Icc (c-r) (c+r)
  have hc : c ∉ H '' (S \ W) := by
    rintro ⟨z,hz,hcz⟩
    exact hz.2 (hF hcz)
  have ho : IsOpen (H '' (S \ W))ᶜ := ((hSlab.diff hW).image hH).isClosed.isOpen_compl
  obtain ⟨e,he,hball⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hc)
  refine ⟨min e r,lt_min he hr,min_le_right _ _,?_⟩
  intro z hz
  change c - min e r < H z ∧ H z < c + min e r at hz
  have hzS : z ∈ S := ⟨by linarith [min_le_right e r,hz.1],
                           by linarith [min_le_right e r,hz.2]⟩
  by_contra hn
  have hb : H z ∈ Metric.ball c e := by
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    exact ⟨by linarith [min_le_left e r,hz.1],by linarith [min_le_left e r,hz.2]⟩
  exact (hball hb) ⟨z,⟨hzS,hn⟩,rfl⟩

/-- In a compact level with finitely many components, the rest of the level
outside one component remains compact. -/
theorem compact_diff_component_of_finite {F : Set M} {p : M} (_hp : p ∈ F)
    (hFin : (Set.range (fun q : F ↦ connectedComponentIn F q.val)).Finite)
    (hC : ∀ x ∈ F, IsCompact (connectedComponentIn F x)) :
    IsCompact (F \ connectedComponentIn F p) := by
  let C := connectedComponentIn F p
  let T : Set (Set M) := (Set.range (fun q : F ↦ connectedComponentIn F q.val)) \ {C}
  have hT : T.Finite := hFin.sdiff
  suffices heq : F \ C = ⋃₀ T by
    rw [heq]
    apply hT.isCompact_sUnion
    rintro _ ⟨⟨x,rfl⟩,_⟩
    exact hC x.val x.property
  ext x
  constructor
  · rintro ⟨hxF,hxC⟩
    refine ⟨connectedComponentIn F x,⟨⟨⟨x,hxF⟩,rfl⟩,?_⟩,mem_connectedComponentIn hxF⟩
    intro he
    exact hxC (he ▸ mem_connectedComponentIn hxF)
  · rintro ⟨_,⟨⟨q,rfl⟩,hqC⟩,hxq⟩
    refine ⟨connectedComponentIn_subset _ _ hxq,?_⟩
    intro hxC
    exact hqC ((connectedComponentIn_eq hxq).trans (connectedComponentIn_eq hxC).symm)

/-- Isolate a distinguished compact component from the rest of its central
level by disjoint open sets and an entire smaller height band. This makes
no assertion that nearby component slices in either open are connected. -/
theorem compactSlab_isolate_level_component [T2Space M] (H : M → ℝ) (hH : Continuous H)
    (c r : ℝ) (hr : 0 < r) (hSlab : IsCompact (H ⁻¹' Icc (c-r) (c+r)))
    (p : M) (hp : H p = c)
    (hFin : (Set.range (fun q : H ⁻¹' {c} ↦ connectedComponentIn (H ⁻¹' {c}) q.val)).Finite)
    (hC : ∀ x ∈ H ⁻¹' {c}, IsCompact (connectedComponentIn (H ⁻¹' {c}) x)) :
    ∃ (U V : Set M) (d : ℝ), IsOpen U ∧ IsOpen V ∧ Disjoint U V ∧ 0 < d ∧ d ≤ r ∧
      U ∩ H ⁻¹' {c} = connectedComponentIn (H ⁻¹' {c}) p ∧
      H ⁻¹' Ioo (c-d) (c+d) ⊆ U ∪ V := by
  let F := H ⁻¹' ({c} : Set ℝ)
  let C := connectedComponentIn F p
  have hpF : p ∈ F := hp
  have hC1 : IsCompact C := hC p hpF
  have hC2 : IsCompact (F \ C) := compact_diff_component_of_finite hpF hFin hC
  have hd : Disjoint C (F \ C) := Set.disjoint_left.mpr (fun _ hx h' ↦ h'.2 hx)
  obtain ⟨U,V,hoU,hoV,hCU,hCV,hUV⟩ := SeparatedNhds.of_isCompact_isCompact hC1 hC2 hd
  have hUF : U ∩ F = C := by
    apply subset_antisymm
    · rintro x ⟨hxU,hxF⟩
      by_contra hxC
      exact Set.disjoint_left.mp hUV hxU (hCV ⟨hxF,hxC⟩)
    · exact fun _ hx ↦ ⟨hCU hx,connectedComponentIn_subset _ _ hx⟩
  have hF : F ⊆ U ∪ V := by
    intro x hx
    by_cases hxC : x ∈ C
    · exact Or.inl (hCU hxC)
    · exact Or.inr (hCV ⟨hx,hxC⟩)
  obtain ⟨d,hd',hdr,hband⟩ := compactSlab_shrink_into_open H hH c r hr hSlab _ (hoU.union hoV) hF
  exact ⟨U,V,d,hoU,hoV,hUV,hd',hdr,hUF,hband⟩

end CannasHarness.Chapter27CompactLevelBand
