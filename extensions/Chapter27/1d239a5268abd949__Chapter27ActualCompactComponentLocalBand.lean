import CannasHarness.Chapter27ActualLevelCoverOverlapGraph
import CannasHarness.Chapter27OriginalCircleCompactLevelGerms
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8500000
noncomputable section
open Set Function Filter Topology Metric
namespace CannasHarness.Smooth.Ch27ActualLevelGluing
open Ch27OriginalLevelGerms
variable {M : Type*} [TopologicalSpace M]

/-- One true positive bound for finitely many independently supplied
positive radii, including the empty family. -/
theorem actual_finite_common_positive_bound {ι : Type*} [Finite ι] (δ : ι → ℝ)
    (hδ : ∀ i, 0<δ i) : ∃ ε>0, ∀ i, ε≤δ i := by
  classical
  letI := Fintype.ofFinite ι
  let S := insert (1 : ℝ) (Finset.univ.image δ)
  have h1 : (1 : ℝ) ∈ S := Finset.mem_insert_self _ _
  let ε := S.min' ⟨1,h1⟩
  have he := S.min'_mem (⟨1,h1⟩ : S.Nonempty)
  have he0 : 0<ε := by
    dsimp only [ε]
    rcases Finset.mem_insert.mp he with h | h
    · rw [h]; exact zero_lt_one
    · obtain ⟨i,_hi,heq⟩ := Finset.mem_image.mp h
      rw [← heq]
      exact hδ i
  exact ⟨ε,he0,fun i => S.min'_le _ (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩))⟩

/-- Original height t is allowed on the center component according to
genuine ambient rise/fall and exact equality at the central height. -/
def actualSideAllows (f : M → ℝ) (c : ℝ) (x : M) (t : ℝ) : Prop :=
  t=c ∨ (t<c ∧ (actualLevelSideProfile f c x).1) ∨ (c<t ∧ (actualLevelSideProfile f c x).2)

/-- One WHOLE actual compact connected level component has a genuine
ambient open neighborhood with connected or empty nearby original level
sections. There is no supplied persistence/overlap graph: actual local
germs give finite neighborhood cover, derive connected overlap graph
on center K, then apply germ again INSIDE each needed overlap to retain
that edge at every sufficiently close permitted height. -/
theorem actual_compact_level_component_local_band
    (f : M → ℝ) (c : ℝ) (K A : Set M)
    (hKc : IsCompact K) (hK : IsConnected K) (hKlevel : K ⊆ f ⁻¹' {c})
    (hA : IsOpen A) (hKA : K⊆A)
    (hIsolate : A ∩ f ⁻¹' {c} ⊆ K)
    (p : M) (hp : p∈K)
    (hGerm : ∀ q∈K, ∀ O : Set M, IsOpen O → q∈O → ActualLocalLevelGerm f c q O) :
    ∃ W : Set M, IsOpen W ∧ K⊆W ∧ W⊆A ∧ W∩f ⁻¹' {c}=K ∧
      ∃ ε>0, ∀ t : ℝ, |t-c|<ε →
        ((W∩f ⁻¹' {t} = ∅) ∨ IsPathConnected (W∩f ⁻¹' {t})) ∧
        ((W∩f ⁻¹' {t}).Nonempty ↔ actualSideAllows f c p t) := by
  classical
  have hG (q : K) := hGerm q.1 q.2 A hA (hKA q.2)
  unfold ActualLocalLevelGerm at hG
  choose U hU hqU hUA hUS δ hδ hLocal using hG
  have hProfileLocal : IsLocallyConstant (fun q : K => actualLevelSideProfile f c q.1) := by
    apply (IsLocallyConstant.iff_exists_open _).mpr
    intro q
    refine ⟨Subtype.val ⁻¹' U q,(hU q).preimage continuous_subtype_val,hqU q,?_⟩
    intro r hr
    exact hUS q r.1 ⟨hr,hKlevel r.2⟩
  have hKtop : IsPreconnected (univ : Set K) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    simpa only [image_univ,Subtype.range_val] using hK.isPreconnected
  have hProfile (q : K) : actualLevelSideProfile f c q.1 = actualLevelSideProfile f c p :=
    hProfileLocal.apply_eq_of_isPreconnected hKtop (mem_univ q) (mem_univ (⟨p,hp⟩ : K))
  obtain ⟨T,hT⟩ := hKc.elim_finite_subcover U hU
    (fun q hq => mem_iUnion.mpr ⟨⟨q,hq⟩,hqU ⟨q,hq⟩⟩)
  have hel (q : M) (hq : q∈K) : ∃ i∈T, q∈U i := by
    simpa only [mem_iUnion,exists_prop] using hT hq
  let I := ↥T
  obtain ⟨i₀,hi₀,_hpU⟩ := hel p hp
  letI : Nonempty I := ⟨⟨i₀,hi₀⟩⟩
  let B : I → Set M := fun i => U i.1
  let W := ⋃ i, B i
  have hWK (q : M) (hq : q∈K) : ∃ i : I, q∈B i := by
    obtain ⟨i,hi,hqi⟩ := hel q hq
    exact ⟨⟨i,hi⟩,hqi⟩
  have hKW : K⊆W := fun q hq => mem_iUnion.mpr (hWK q hq)
  have hWA : W⊆A := by
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp hq
    exact hUA i.1 hi
  have hWc : W ∩ f ⁻¹' {c} = K := by
    exact Subset.antisymm (fun _ hq => hIsolate ⟨hWA hq.1,hq.2⟩)
      (fun _ hq => ⟨hKW hq,hKlevel hq⟩)
  let V (t : ℝ) (i : I) := B i ∩ f ⁻¹' ({t} : Set ℝ)
  have hMeet (i : I) : (K ∩ B i).Nonempty := ⟨i.1.1,i.1.2,hqU i.1⟩
  have hPair (i j : I) : ∃ r>0, ∀ t : ℝ, |t-c|<r →
      actualSideAllows f c p t → actualFiberCoverOverlap K B i j → (V t i ∩ V t j).Nonempty := by
    by_cases h : actualFiberCoverOverlap K B i j
    · obtain ⟨q,hq,hi,hj⟩ := h
      obtain ⟨Q,_hQ,_hqQ,hQsub,_hQprof,r,hr,hQloc⟩ :=
        hGerm q hq (B i ∩ B j) ((hU i.1).inter (hU j.1)) ⟨hi,hj⟩
      refine ⟨r,hr,?_⟩
      intro t ht hs _
      have hs' : actualSideAllows f c q t := by
        unfold actualSideAllows at hs ⊢
        rw [hProfile (⟨q,hq⟩ : K)]
        exact hs
      obtain ⟨y,hy⟩ := (hQloc t ht).2.mpr hs'
      exact ⟨y,⟨(hQsub hy.1).1,hy.2⟩,⟨(hQsub hy.1).2,hy.2⟩⟩
    · exact ⟨1,zero_lt_one,fun _ _ _ ha => (h ha).elim⟩
  have hP (ij : I × I) := hPair ij.1 ij.2
  choose η hη hKeep using hP
  let radii : I ⊕ (I × I) → ℝ := Sum.elim (fun i => δ i.1) η
  have hradii (i : I ⊕ (I × I)) : 0<radii i := by cases i with
    | inl i => exact hδ i.1
    | inr i => exact hη i
  obtain ⟨ε,hε,hbound⟩ := actual_finite_common_positive_bound radii hradii
  refine ⟨W,isOpen_iUnion (fun i => hU i.1),hKW,hWA,hWc,ε,hε,?_⟩
  intro t ht
  have hBound (i : I) : |t-c|<δ i.1 := ht.trans_le (hbound (.inl i))
  have hShape (i : I) : V t i = ∅ ∨ IsPathConnected (V t i) := (hLocal i.1 t (hBound i)).1
  have hSide (i : I) : (V t i).Nonempty ↔ actualSideAllows f c p t := by
    unfold actualSideAllows
    rw [← hProfile i.1]
    exact (hLocal i.1 t (hBound i)).2
  have hUni : W∩f ⁻¹' {t}=⋃ i, V t i := by
    change (⋃ i, B i) ∩ f ⁻¹' {t}=⋃ i, B i∩f ⁻¹' {t}
    exact iUnion_inter _ _
  rw [hUni]
  by_cases hs : actualSideAllows f c p t
  · have hV (i : I) : IsPathConnected (V t i) := by
      rcases hShape i with he | hc
      · have hne := (hSide i).mpr hs
        rw [he] at hne
        exact (not_nonempty_empty hne).elim
      · exact hc
    have hKp (i j : I) (hij : actualFiberCoverOverlap K B i j) :
        (V t i ∩ V t j).Nonempty := hKeep (i,j) t (ht.trans_le (hbound (.inr (i,j)))) hs hij
    have hpath := actual_level_retained_overlap_path_glue K hK.isPreconnected B (V t)
      (fun i => hU i.1) hWK hMeet hV hKp
    exact ⟨Or.inr hpath,iff_of_true hpath.nonempty hs⟩
  · have hem : (⋃ i, V t i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨i,hi⟩ := mem_iUnion.mp hq
      exact hs ((hSide i).mp ⟨q,hi⟩)
    exact ⟨Or.inl hem,by rw [hem]; exact iff_of_false Set.not_nonempty_empty hs⟩

#print axioms actual_finite_common_positive_bound
#print axioms actual_compact_level_component_local_band
end CannasHarness.Smooth.Ch27ActualLevelGluing
