import CannasHarness.Chapter27ActualLayerBoundaryComponents
import CannasHarness.Chapter27ActualClosedFiniteOverlapGraph
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 10500000
noncomputable section
open Set Function Filter Topology Relation
namespace CannasHarness.Smooth.Ch27ActualFiniteLevelStack
universe u
variable {M : Type u} [TopologicalSpace M]

/-- Genuine compact-height layer assembly: an ordered finite cover
by actual closed bands with connected pieces and connected-or-empty
level intersections. Adjacent layers meet only at their shared
boundary. At most one neighbor on either side follows from *actual*
connected fiber components, not an incidence hypothesis. The ambient
connectedness forces exactly one chain of nonempty pieces, so every
original scalar fiber is preconnected. -/
theorem actual_ordered_closed_layers_give_connected_fibers [ConnectedSpace M]
    (f : M → ℝ) (n : ℕ) (c : ℕ → ℝ)
    (hc : ∀ i j : ℕ, i<j → j≤n → c i<c j)
    (L : ∀ k : Fin n, ActualClosedBandLayer f (c k.val) (c (k.val+1)))
    (hCov : ∀ x : M, ∃ k : Fin n, f x ∈ Icc (c k.val) (c (k.val+1))) :
    ∀ t : ℝ, IsPreconnected (f ⁻¹' ({t} : Set ℝ)) := by
  classical
  let V := Σ k : Fin n, (L k).Index
  let W (v : V) := (L v.1).piece v.2
  let h (v : V) := v.1.val
  letI (k : Fin n) : Finite (L k).Index := (L k).finiteIndex
  letI : Finite V := inferInstanceAs (Finite (Σ k : Fin n, (L k).Index))
  have hWc (v : V) : IsClosed (W v) := (L v.1).closed v.2
  have hWn (v : V) : (W v).Nonempty := ((L v.1).connected v.2).nonempty
  have hLift (x : M) (k : Fin n) (hx : f x ∈ Icc (c k.val) (c (k.val+1))) :
      ∃ i : (L k).Index, x∈(L k).piece i := by
    have hMem : x∈⋃ i, (L k).piece i := by rw [(L k).cover]; exact hx
    exact mem_iUnion.mp hMem
  have hWV (x : M) : ∃ v : V, x∈W v := by
    obtain ⟨k,hk⟩ := hCov x
    obtain ⟨i,hi⟩ := hLift x k hk
    exact ⟨⟨k,i⟩,hi⟩
  have hWBand (v : V) (x : M) (hx : x∈W v) : f x ∈ Icc (c (h v)) (c (h v+1)) := by
    change x∈f ⁻¹' Icc (c v.1.val) (c (v.1.val+1))
    rw [← (L v.1).cover]
    exact mem_iUnion.mpr ⟨v.2,hx⟩
  have hAtSame (v w : V) (he : h v=h w) (hI : (W v∩W w).Nonempty) : v=w := by
    rcases v with ⟨k,i⟩
    rcases w with ⟨j,l⟩
    have he' : k=j := Fin.ext he
    subst j
    have hIL : i=l := by
      by_contra! hn
      obtain ⟨x,hxi,hxl⟩ := hI
      exact Set.disjoint_left.mp ((L k).disjoint hn) hxi hxl
    subst l
    rfl
  let R (v w : V) := h w=h v+1 ∧ (W v∩W w).Nonempty
  have hNeighbors (v w : V) (hI : (W v∩W w).Nonempty) : EqvGen R v w := by
    obtain ⟨x,hv,hw⟩ := hI
    have hvB := hWBand v x hv
    have hwB := hWBand w x hw
    rcases lt_trichotomy (h v) (h w) with hl | he | hg
    · have hstep : h w=h v+1 := by
        by_contra! hne
        have hfar : h v+1<h w := by omega
        exact (not_lt.mpr (hwB.1.trans hvB.2)) (hc _ _ hfar w.1.isLt.le)
      exact EqvGen.rel _ _ ⟨hstep,⟨x,hv,hw⟩⟩
    · have hh := hAtSame v w he ⟨x,hv,hw⟩
      subst w
      exact EqvGen.refl _
    · have hstep : h v=h w+1 := by
        by_contra! hne
        have hfar : h w+1<h v := by omega
        exact (not_lt.mpr (hvB.1.trans hwB.2)) (hc _ _ hfar v.1.isLt.le)
      exact EqvGen.symm _ _ (EqvGen.rel _ _ ⟨hstep,⟨x,hw,hv⟩⟩)
  have hGraph (v w : V) : EqvGen R v w := by
    have hG := actual_closed_finite_cover_overlap_connected W hWc hWn hWV v w
    induction hG with
    | rel i j hij => exact hNeighbors i j hij
    | refl => exact EqvGen.refl _
    | symm x y _ ih => exact EqvGen.symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact EqvGen.trans _ _ _ ih₁ ih₂
  have hSeam (v w : V) (hR : R v w) :
      ((W v∩W w)∩f ⁻¹' {c (h v+1)}).Nonempty := by
    obtain ⟨x,hxv,hxw⟩ := hR.2
    have hxv' := (hWBand v x hxv).2
    have hxw' := (hWBand w x hxw).1
    rw [hR.1] at hxw'
    exact ⟨x,⟨hxv,hxw⟩,mem_singleton_iff.mpr (le_antisymm hxv' hxw')⟩
  have hOut : ∀ ⦃v w z : V⦄, R v w → R v z → w=z := by
    intro v w z hW hZ
    rcases w with ⟨kw,iw⟩
    rcases z with ⟨kz,iz⟩
    have he : kw=kz := Fin.ext (hW.1.trans hZ.1.symm)
    subst kz
    let t := c (h v+1)
    have hv : t∈Icc (c v.1.val) (c (v.1.val+1)) :=
      ⟨(hc _ _ (Nat.lt_succ_self _) v.1.isLt).le,le_rfl⟩
    have hw : t∈Icc (c kw.val) (c (kw.val+1)) := by
      have he' : kw.val=h v+1 := hW.1
      have ht : t=c kw.val := (congrArg c he').symm
      rw [ht]
      exact ⟨le_rfl,(hc _ _ (Nat.lt_succ_self _) kw.isLt).le⟩
    have hii : iw=iz := actual_two_layers_unique_neighbor f _ _ _ _ t (L v.1) (L kw) hv hw
      v.2 iw iz (hSeam v ⟨kw,iw⟩ hW) (hSeam v ⟨kw,iz⟩ hZ)
    subst iz
    rfl
  have hIn : ∀ ⦃v w z : V⦄, R w v → R z v → w=z := by
    intro v w z hW hZ
    rcases w with ⟨kw,iw⟩
    rcases z with ⟨kz,iz⟩
    have he : kw=kz := Fin.ext (Nat.add_right_cancel (hW.1.symm.trans hZ.1))
    subst kz
    let t := c (kw.val+1)
    have hw : t∈Icc (c kw.val) (c (kw.val+1)) :=
      ⟨(hc _ _ (Nat.lt_succ_self _) kw.isLt).le,le_rfl⟩
    have hv : t∈Icc (c v.1.val) (c (v.1.val+1)) := by
      have ht : t=c v.1.val := (congrArg c hW.1).symm
      rw [ht]
      exact ⟨le_rfl,(hc _ _ (Nat.lt_succ_self _) v.1.isLt).le⟩
    have hSw (i : (L kw).Index) (hI : R ⟨kw,i⟩ v) :
        (((L v.1).piece v.2∩(L kw).piece i)∩f ⁻¹' {t}).Nonempty := by
      obtain ⟨x,hx,hxt⟩ := hSeam ⟨kw,i⟩ v hI
      exact ⟨x,⟨hx.2,hx.1⟩,hxt⟩
    have hii : iw=iz := actual_two_layers_unique_neighbor f _ _ _ _ t (L v.1) (L kw) hv hw
      v.2 iw iz (hSw iw hW) (hSw iz hZ)
    subst iz
    rfl
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨v,_hv⟩ := hWV x
  letI : Nonempty V := ⟨v⟩
  have hRaise : ∀ ⦃x y : V⦄, R x y → h y = h x+1 := by
    intro x y hr
    exact hr.1
  have hHeight : Injective h := actual_unbranched_layer_stack_height_injective h R
    hRaise hOut hIn hGraph
  intro t
  by_cases hN : (f ⁻¹' ({t} : Set ℝ)).Nonempty
  · obtain ⟨q,hq⟩ := hN
    have hqt : f q=t := mem_singleton_iff.mp hq
    obtain ⟨k,hk⟩ := hCov q
    obtain ⟨i,hi⟩ := hLift q k hk
    have ht : t∈Icc (c k.val) (c (k.val+1)) := by simpa only [hqt] using hk
    have he : f ⁻¹' ({t} : Set ℝ) = (L k).piece i ∩ f ⁻¹' {t} := by
      apply Subset.antisymm _ inter_subset_right
      intro y hy
      have hyt : f y=t := mem_singleton_iff.mp hy
      have hY : f y∈Icc (c k.val) (c (k.val+1)) := by rwa [hyt]
      obtain ⟨j,hj⟩ := hLift y k hY
      have hSame : (⟨k,j⟩ : V) = ⟨k,i⟩ := hHeight rfl
      have hji : j=i := eq_of_heq (Sigma.mk.inj_iff.mp hSame).2
      exact ⟨hji ▸ hj,hy⟩
    rw [he]
    rcases (L k).level i t ht with hem | hConn'
    · rw [hem]; exact isPreconnected_empty
    · exact hConn'.isPreconnected
  · rw [not_nonempty_iff_eq_empty.mp hN]
    exact isPreconnected_empty

#print axioms actual_ordered_closed_layers_give_connected_fibers
end CannasHarness.Smooth.Ch27ActualFiniteLevelStack
