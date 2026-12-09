import CannasHarness.NativeStabilizerContinuous

open Set Topology
open scoped Manifold ContDiff
namespace CannasHarness.NativeInvariantNeighborhood

section Action
variable {G M : Type*} [Group G] [MulAction G M]

/-- Points whose whole orbit lies in the prescribed coordinate domain. -/
def invariantCore (U : Set M) : Set M := {x | ∀ g : G, g • x ∈ U}

theorem invariantCore_subset (U : Set M) : invariantCore (G := G) U ⊆ U := by
  intro x hx
  simpa only [one_smul] using hx (1 : G)

theorem smul_mem_invariantCore_iff (U : Set M) (g : G) (x : M) :
    g • x ∈ invariantCore (G := G) U ↔ x ∈ invariantCore (G := G) U := by
  constructor
  · intro hx h
    simpa only [← mul_smul, inv_mul_cancel_right] using hx (h * g⁻¹)
  · intro hx h
    simpa only [mul_smul] using hx (h * g)

theorem subset_invariantCore_of_mapsTo {U V : Set M} (hVU : V ⊆ U)
    (hV : ∀ g : G, MapsTo (fun x : M ↦ g • x) V V) :
    V ⊆ invariantCore (G := G) U :=
  fun _ hx g ↦ hVU (hV g hx)

variable [TopologicalSpace G] [TopologicalSpace M]

theorem isOpen_invariantCore [CompactSpace G]
    (hc : Continuous (fun q : G × M ↦ q.1 • q.2)) {U : Set M} (hU : IsOpen U) :
    IsOpen (invariantCore (G := G) U) := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let W := (fun q : G × M ↦ q.1 • q.2) ⁻¹' U
  have hW : IsOpen W := hU.preimage hc
  have hp : (univ : Set G) ×ˢ ({x} : Set M) ⊆ W := by
    rintro ⟨g,y⟩ ⟨_,hy⟩
    change g • y ∈ U
    rw [show y = x from mem_singleton_iff.mp hy]
    exact hx g
  obtain ⟨S,T,_,hT,hS,hxT,hST⟩ :=
    generalized_tube_lemma isCompact_univ isCompact_singleton hW hp
  refine Filter.mem_of_superset (hT.mem_nhds (hxT (mem_singleton x))) ?_
  intro y hy g
  have hgy : (g,y) ∈ S ×ˢ T := ⟨hS (mem_univ g),hy⟩
  exact hST hgy

end Action

section Stabilizer
variable {G M H F K P : Type*} [Group G] [MulAction G M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace H]
  (I : ModelWithCorners ℝ F H) [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [NormedAddCommGroup P] [NormedSpace ℝ P] [TopologicalSpace K]
  (J : ModelWithCorners ℝ P K) [TopologicalSpace G] [ChartedSpace K G] [CompactSpace G]

/-- At a point of a smooth compact group action, the entire stabilizer
preserves one open domain inside the actual chart at that point. -/
theorem stabilizer_chart_domain (p : M)
    (hs : ContMDiff (J.prod I) I 1 (fun q : G × M ↦ q.1 • q.2)) :
    ∃ V : Set M, IsOpen V ∧ p ∈ V ∧ V ⊆ (chartAt H p).source ∧
      ∀ (g : ↥(MulAction.stabilizer G p)) (x : M), g • x ∈ V ↔ x ∈ V := by
  let U := (chartAt H p).source
  let L := ↥(MulAction.stabilizer G p)
  have hc := hs.continuous
  letI : CompactSpace L := NativeStabilizerContinuous.stabilizer_compact p
    (hc.comp (continuous_id.prodMk continuous_const))
  have hcL : Continuous (fun q : L × M ↦ q.1 • q.2) :=
    hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  refine ⟨invariantCore (G := L) U, isOpen_invariantCore hcL (chartAt H p).open_source,
    ?_, invariantCore_subset U, smul_mem_invariantCore_iff U⟩
  intro g
  change g.val • p ∈ U
  rw [show g.val • p = p from g.property]
  exact mem_chart_source H p

end Stabilizer
end CannasHarness.NativeInvariantNeighborhood
