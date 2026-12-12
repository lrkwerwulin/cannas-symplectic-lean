import CannasHarness.Chapter27ActualCompactComponentLocalBand
import CannasHarness.Chapter27ActualFiniteLevelDisjointOpenNeighborhoods
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 9000000
noncomputable section
open Set Function Filter Topology Metric
namespace CannasHarness.Smooth.Ch27ActualLevelGluing
open Ch27OriginalLevelGerms Ch27ActualRegularChart
variable {M : Type*} [TopologicalSpace M]

/-- The actual ambient point set of a genuine connected component of
the indicated ORIGINAL level subtype. -/
def actualAmbientLevelComponent (f : M → ℝ) (c : ℝ)
    (i : ConnectedComponents (f ⁻¹' ({c} : Set ℝ))) : Set M :=
  Subtype.val '' ((ConnectedComponents.mk) ⁻¹' {i})

/-- The actual inverse image of a neighborhood of the entire base
height splits into finitely many disjoint open chambers, one per true
base-level component. Each nearby level meets one chamber in either
the empty set or a single path-connected piece, with exact membership
flag of that base-level component. No supplied critical band
partition, anchor, local path atlas, or compact confinement witness
except the explicitly stipulated controlled point germs. -/
theorem actual_compact_level_crossing_partition [CompactSpace M] [T2Space M]
    (f : M → ℝ) (hf : Continuous f) (c : ℝ)
    (hGerm : ∀ q : M, f q=c → ∀ A : Set M, IsOpen A → q∈A → ActualLocalLevelGerm f c q A) :
    let L := f ⁻¹' ({c} : Set ℝ)
    ∃ r : ConnectedComponents L → L, (∀ i, ConnectedComponents.mk (r i)=i) ∧
      ∃ W : ConnectedComponents L → Set M, (∀ i, IsOpen (W i)) ∧ Pairwise (Disjoint on W) ∧
        (∀ i, W i ∩ L = actualAmbientLevelComponent f c i) ∧
        ∃ ε>0, ∀ t : ℝ, |t-c|<ε →
          f ⁻¹' ({t} : Set ℝ) ⊆ ⋃ i, W i ∧
          ∀ i, ((W i ∩ f ⁻¹' {t})=∅ ∨ IsPathConnected (W i ∩ f ⁻¹' {t})) ∧
            ((W i ∩ f ⁻¹' {t}).Nonempty ↔ actualSideAllows f c (r i).1 t) := by
  classical
  let L := f ⁻¹' ({c} : Set ℝ)
  let T := ConnectedComponents L
  have hL : IsClosed L := isClosed_singleton.preimage hf
  have hloc (q : M) (hq : q∈L) (A : Set M) (hA : IsOpen A) (hqA : q∈A) :
      ∃ W : Set M, IsOpen W ∧ q∈W ∧ W⊆A ∧ IsPathConnected (W∩L) := by
    obtain ⟨W,hW,hqW,hWA,_hProf,δ,hδ,H⟩ := hGerm q (mem_singleton_iff.mp hq) A hA hqA
    obtain ⟨hE,_hN⟩ := H c (by simpa only [sub_self,abs_zero] using hδ)
    refine ⟨W,hW,hqW,hWA,?_⟩
    rcases hE with hz | hc
    · have hne : q∈W∩f⁻¹' {c} := ⟨hqW,hq⟩
      rw [hz] at hne
      exact False.elim hne
    · exact hc
  letI : Finite T := (actual_closed_fiber_finite_clopen_components L hL hloc).1
  choose r hr using (ConnectedComponents.surjective_coe (α := L))
  let K := actualAmbientLevelComponent f c
  have hKimg (i : T) : K i = Subtype.val '' connectedComponent (r i) := by
    change Subtype.val '' (ConnectedComponents.mk ⁻¹' {i}) = _
    have hPre : (ConnectedComponents.mk ⁻¹' {i} : Set L) = connectedComponent (r i) := by
      calc
        (ConnectedComponents.mk ⁻¹' {i} : Set L) =
            ConnectedComponents.mk ⁻¹' {ConnectedComponents.mk (r i)} := by rw [hr i]
        _ = connectedComponent (r i) := connectedComponents_preimage_singleton
    rw [hPre]
  have hKC (i : T) : IsConnected (K i) := by
    rw [hKimg]
    exact isConnected_connectedComponent.image _ continuous_subtype_val.continuousOn
  have hKcls (i : T) : IsClosed (K i) := by
    rw [hKimg]
    exact hL.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  have hKL (i : T) : K i ⊆ L := by
    rintro q ⟨x,_hx,rfl⟩
    exact x.2
  have hrK (i : T) : (r i).1 ∈ K i := ⟨r i,mem_singleton_iff.mpr (hr i),rfl⟩
  have hKcover (q : M) (hq : q∈L) : ∃ i : T, q∈K i := by
    let x : L := ⟨q,hq⟩
    exact ⟨ConnectedComponents.mk x,⟨x,mem_singleton_iff.mpr rfl,rfl⟩⟩
  have hKd : Pairwise (Disjoint on K) := by
    intro i j hij
    apply Set.disjoint_left.mpr
    rintro q ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have he' : y=x := Subtype.ext he
    have hx' : ConnectedComponents.mk x=i := mem_singleton_iff.mp hx
    have hy' : ConnectedComponents.mk y=j := mem_singleton_iff.mp hy
    exact hij (hx'.symm.trans ((congrArg ConnectedComponents.mk he').symm.trans hy'))
  obtain ⟨O,hO,hOd⟩ := actual_finite_level_disjoint_open_neighborhoods K hKcls hKd
  have hIso (i : T) : O i ∩ L ⊆ K i := by
    intro q hq
    obtain ⟨j,hj⟩ := hKcover q hq.2
    have hjO : q∈O j := (hO j).2 hj
    have he : j=i := by
      by_contra! hn
      exact Set.disjoint_left.mp (hOd (Ne.symm hn)) hq.1 hjO
    exact he ▸ hj
  have hcpt (i : T) := actual_compact_level_component_local_band f c (K i) (O i)
    (hKcls i).isCompact (hKC i) (hKL i) (hO i).1 (hO i).2 (hIso i) (r i).1 (hrK i)
    (fun q hq => hGerm q (mem_singleton_iff.mp (hKL i hq)))
  choose W hW hKW hWO hWL δ hδ hBand using hcpt
  have hWd : Pairwise (Disjoint on W) := fun i j hij => Disjoint.mono (hWO i) (hWO j) (hOd hij)
  have hAll : L ⊆ ⋃ i, W i := by
    intro q hq
    obtain ⟨i,hi⟩ := hKcover q hq
    exact mem_iUnion.mpr ⟨i,hKW i hi⟩
  obtain ⟨δ₀,hδ₀,hCap⟩ := actual_compact_level_capture_window f hf c (⋃ i, W i) (isOpen_iUnion hW) hAll
  obtain ⟨δ₁,hδ₁,hmin⟩ := actual_finite_common_positive_bound δ hδ
  let ε := min δ₀ δ₁
  have hε : 0<ε := lt_min hδ₀ hδ₁
  refine ⟨r,hr,W,hW,hWd,hWL,ε,hε,?_⟩
  intro t ht
  have ht₀ := abs_lt.mp (ht.trans_le (min_le_left δ₀ δ₁))
  have hBandt : f ⁻¹' ({t} : Set ℝ) ⊆ ⋃ i, W i := by
    intro q hq
    apply hCap
    change f q ∈ Ioo (c-δ₀) (c+δ₀)
    have hqt : f q=t := mem_singleton_iff.mp hq
    exact ⟨by linarith [ht₀.1],by linarith [ht₀.2]⟩
  exact ⟨hBandt,fun i => hBand i t (ht.trans_le ((min_le_right δ₀ δ₁).trans (hmin i)))⟩

/-- A true partition of a level into disjoint open ambient pieces with
exactly path-connected live slices gives genuine connected component
labels at that height, not just a bound on the number of slices. -/
theorem actual_level_component_lookup_equiv {ι : Type*}
    (f : M → ℝ) (t : ℝ) (W : ι → Set M) (hW : ∀ i, IsOpen (W i))
    (hWd : Pairwise (Disjoint on W)) (hcover : f ⁻¹' ({t} : Set ℝ) ⊆ ⋃ i, W i)
    (hSlice : ∀ i, ((W i ∩ f ⁻¹' {t})=∅ ∨ IsPathConnected (W i ∩ f ⁻¹' {t}))) :
    let F := f ⁻¹' ({t} : Set ℝ)
    ∃ e : ConnectedComponents F ≃ {i : ι // (W i ∩ F).Nonempty},
      ∀ q : F, q.1 ∈ W (e (ConnectedComponents.mk q)).1 := by
  classical
  let F := f ⁻¹' ({t} : Set ℝ)
  let I := {i : ι // (W i ∩ F).Nonempty}
  let V : I → Set F := fun i => Subtype.val ⁻¹' W i.1
  have hCover (q : F) : ∃ i : I, q∈V i := by
    obtain ⟨i,hqi⟩ := mem_iUnion.mp (hcover q.2)
    exact ⟨⟨i,⟨q.1,hqi,q.2⟩⟩,hqi⟩
  have hC : ⋃ i, V i = univ := iUnion_eq_univ_iff.mpr hCover
  have hVo (i : I) : IsOpen (V i) := (hW i.1).preimage continuous_subtype_val
  have hVd : Pairwise (Disjoint on V) := by
    intro i j hij
    exact (hWd (fun h => hij (Subtype.ext h))).preimage _
  have hVc (i : I) : IsClopen (V i) := by
    refine ⟨?_,hVo i⟩
    apply isOpen_compl_iff.mp
    have hI : (V i)ᶜ = ⋃ j : {j : I // j≠i}, V j.1 := by
      ext q
      constructor
      · intro hq
        obtain ⟨j,hjq⟩ := hCover q
        have hjne : j≠i := fun he => hq (he ▸ hjq)
        exact mem_iUnion.mpr ⟨⟨j,hjne⟩,hjq⟩
      · intro hq
        obtain ⟨j,hjq⟩ := mem_iUnion.mp hq
        exact fun hy => Set.disjoint_left.mp (hVd j.2) hjq hy
    rw [hI]
    exact isOpen_iUnion (fun j => hVo j.1)
  have hVconn (i : I) : IsConnected (V i) := by
    rcases hSlice i.1 with he | hpc
    · have h := i.2
      rw [he] at h
      exact (not_nonempty_empty h).elim
    · have hh := hpc.preimage_coe (inter_subset_right : W i.1 ∩ F ⊆ F)
      have he : ((Subtype.val : F → M) ⁻¹' (W i.1∩F)) = V i := by
        ext x
        exact ⟨fun h => h.1,fun h => ⟨h,x.2⟩⟩
      rw [he] at hh
      exact hh.isConnected
  let e := ConnectedComponents.equivOfIsClopenOfIsConnected hVc hVd hC hVconn
  refine ⟨e,?_⟩
  intro q
  obtain ⟨i,hi⟩ := hCover q
  have he : e (ConnectedComponents.mk q)=i :=
    ConnectedComponents.equivOfIsClopenOfIsConnected_mk hVc hVd hC hVconn q hi
  rw [he]
  exact hi

#print axioms actualAmbientLevelComponent
#print axioms actual_compact_level_crossing_partition
#print axioms actual_level_component_lookup_equiv
end CannasHarness.Smooth.Ch27ActualLevelGluing
