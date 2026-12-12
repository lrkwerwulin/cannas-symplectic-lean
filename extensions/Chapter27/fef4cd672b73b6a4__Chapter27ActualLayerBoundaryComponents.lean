import CannasHarness.Chapter27ActualCriticalClosedBandConnectedPieces
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 7300000
noncomputable section
open Set Function Filter Topology
namespace CannasHarness.Smooth.Ch27ActualFiniteLevelStack
universe u
variable {M : Type u} [TopologicalSpace M]

/-- At any actual point of a true layer, its slice piece equals the
genuine connected component of the original level subtype. Closed
pieces restrict to clopen level pieces because the family is finite. -/
theorem actual_layer_piece_is_whole_level_component
    (f : M → ℝ) (a b t : ℝ) (L : ActualClosedBandLayer f a b) (h : t∈Icc a b)
    (i : L.Index) (x : f ⁻¹' ({t} : Set ℝ)) (hx : x.1∈L.piece i) :
    connectedComponent x = Subtype.val ⁻¹' L.piece i := by
  classical
  let F := f ⁻¹' ({t} : Set ℝ)
  letI := L.finiteIndex
  let V (j : L.Index) : Set F := Subtype.val ⁻¹' L.piece j
  have hc (y : F) : ∃ j, y∈V j := by
    have hy : f y.1 = t := mem_singleton_iff.mp y.2
    have hB : y.1∈⋃ j, L.piece j := by rw [L.cover]; change f y.1∈Icc a b; rwa [hy]
    obtain ⟨j,hj⟩ := mem_iUnion.mp hB
    exact ⟨j,hj⟩
  have hEq : (V i)ᶜ = ⋃ j : {j : L.Index // j≠i}, V j.1 := by
    ext y
    constructor
    · intro hy
      obtain ⟨j,hj⟩ := hc y
      have hne : j≠i := fun he => hy (he ▸ hj)
      exact mem_iUnion.mpr ⟨⟨j,hne⟩,hj⟩
    · intro hy hy'
      obtain ⟨j,hj⟩ := mem_iUnion.mp hy
      exact Set.disjoint_left.mp (L.disjoint j.2) hj hy'
  have hVcl : IsClopen (V i) := by
    refine ⟨(L.closed i).preimage continuous_subtype_val,?_⟩
    apply isClosed_compl_iff.mp
    rw [hEq]
    exact isClosed_iUnion_of_finite (fun j : {j : L.Index // j≠i} =>
      (L.closed j.1).preimage continuous_subtype_val)
  have hInter : IsPreconnected (L.piece i ∩ f ⁻¹' {t}) := by
    rcases L.level i t h with he | hConn
    · rw [he]; exact isPreconnected_empty
    · exact hConn.isPreconnected
  have hVal : (Subtype.val : F→M) '' V i = L.piece i ∩ f ⁻¹' {t} := by
    ext y
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact ⟨hz,z.2⟩
    · rintro ⟨hy,hf⟩
      exact ⟨⟨y,hf⟩,hy,rfl⟩
  have hVConn : IsPreconnected (V i) :=
    Topology.IsInducing.subtypeVal.isPreconnected_image.mp (by rwa [hVal])
  exact Subset.antisymm (hVcl.connectedComponent_subset hx)
    (hVConn.subset_connectedComponent hx)

/-- At a genuine shared boundary height, one left-band piece
cannot meet two different right-band pieces. Both are the original
level component by actual finite closed partition topology. -/
theorem actual_two_layers_unique_neighbor
    (f : M → ℝ) (a b c d t : ℝ) (L : ActualClosedBandLayer f a b)
    (R : ActualClosedBandLayer f c d) (hL : t∈Icc a b) (hR : t∈Icc c d)
    (i : L.Index) (j k : R.Index)
    (hj : ((L.piece i ∩ R.piece j) ∩ f ⁻¹' {t}).Nonempty)
    (hk : ((L.piece i ∩ R.piece k) ∩ f ⁻¹' {t}).Nonempty) :
    j=k := by
  obtain ⟨x,⟨hxL,hxR⟩,hxt⟩ := hj
  obtain ⟨y,⟨hyL,hyR⟩,hyt⟩ := hk
  let x' : f ⁻¹' ({t} : Set ℝ) := ⟨x,hxt⟩
  let y' : f ⁻¹' ({t} : Set ℝ) := ⟨y,hyt⟩
  have hLead := actual_layer_piece_is_whole_level_component f a b t L hL i x' hxL
  have hOther := actual_layer_piece_is_whole_level_component f c d t R hR j x' hxR
  have hyy : y'∈connectedComponent x' := by rw [hLead]; exact hyL
  have hyj : y∈R.piece j := by rw [hOther] at hyy; exact hyy
  by_contra! hn
  exact Set.disjoint_left.mp (R.disjoint hn) hyj hyR

#print axioms actual_layer_piece_is_whole_level_component
#print axioms actual_two_layers_unique_neighbor
end CannasHarness.Smooth.Ch27ActualFiniteLevelStack
