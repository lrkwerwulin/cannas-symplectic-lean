import CannasHarness.Chapter05MinimalFreeDiskPseudoWalk

/-! A genuine closed disk pseudo-walk off the fixed set can be realized
as a nontrivial periodic orbit of a compactly perturbed homeomorphism.
At each isotopy time the perturbed map has exactly the old fixed points. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05RealizeMinimalDiskPseudoWalk
open Set Function
open Ch05FiniteFreeDiskIsotopy Ch05MinimalFreeDiskPseudoWalk

/-- The local perturbation really realizes a periodic orbit for a new
ambient homeomorphism, not a periodic orbit for the unmodified map.
The construction is through actual homeomorphisms preserving the exact
fixed-point set at every time. -/
theorem realize_closed_disk_pseudoWalk {ι X : Type*} [TopologicalSpace X] [T2Space X]
    (F : X ≃ₜ X) (D : ι → Set X) (hd : Pairwise (Disjoint on D))
    (ho : ∀ i, IsOpen (D i)) (hfree : ∀ i, Disjoint (F '' D i) (D i))
    (E : ∀ i, D i ≃ₜ (ℝ × ℝ)) (hex : Nonempty (ClosedDiskPseudoWalk F D)) :
    ∃ (K : Set X) (H : ℝ → X ≃ₜ X) (x : X) (n : ℕ),
      IsCompact K ∧ K ⊆ {y | ∃ i, y ∈ D i} ∧
      (Continuous (fun v : ℝ × X => H v.1 v.2)) ∧
      (Continuous (fun v : ℝ × X => (H v.1).symm v.2)) ∧
      (∀ y, H 0 y = F y) ∧ (∀ t y, F y ∉ K → H t y = F y) ∧
      (∀ t y, H t y = y ↔ F y = y) ∧
      1 < n ∧ (H 1 : X → X)^[n] x = x ∧ H 1 x ≠ x := by
  classical
  obtain ⟨W, hnorepeat⟩ := shortest_closed_disk_pseudoWalk_no_repeat hd hex
  let Jump := {k : Fin W.length // F (W.point k.val) ≠ W.point (k.val + 1)}
  have hselect : ∀ k : Jump, ∃ i, F (W.point k.1.val) ∈ D i ∧ W.point (k.1.val + 1) ∈ D i :=
    fun k => (W.step k.1.val k.1.isLt).move.resolve_left k.2
  choose I hp hq using hselect
  let B : Jump → Set X := D ∘ I
  have hb : Pairwise (Disjoint on B) := by
    intro k l hkl
    apply hd
    intro he
    apply hkl
    apply Subtype.ext
    apply Fin.ext
    exact hnorepeat (I k) k.1.val l.1.val k.1.isLt l.1.isLt (hq k) (he.symm ▸ hq l)
  let P : ∀ k, B k := fun k => ⟨F (W.point k.1.val), hp k⟩
  let Q : ∀ k, B k := fun k => ⟨W.point (k.1.val + 1), hq k⟩
  let L : List Jump := (Finset.univ : Finset Jump).toList
  have hL : L.Nodup := Finset.nodup_toList _
  obtain ⟨K, G, hK, hsub, hG, hGi, h0, h1, hOff, hfix⟩ :=
    assemble_finite_free_disk_point_moves F B hb (fun k => ho (I k))
      (fun k => hfree (I k)) (fun k => E (I k)) P Q L hL
  let H : ℝ → X ≃ₜ X := fun t => F.trans (G t)
  have hstep : ∀ k < W.length, H 1 (W.point k) = W.point (k + 1) := by
    intro k hk
    have hs := W.step k hk
    change G 1 (F (W.point k)) = W.point (k + 1)
    by_cases he : F (W.point k) = W.point (k + 1)
    · have hoff : F (W.point k) ∉ K := by
        intro hz
        obtain ⟨j, _, hj⟩ := hsub hz
        have hkD : W.point (k + 1) ∈ D (I j) :=
          (pseudoStep_image_in_disk_iff hd hs (I j)).mp hj
        have hkj : k = j.1.val := hnorepeat (I j) k j.1.val hk j.1.isLt hkD (hq j)
        exact j.2 (hkj ▸ he)
      exact (hOff 1 _ hoff).trans he
    · let j : Jump := ⟨⟨k, hk⟩, he⟩
      exact h1 j (by simp [L])
  have hit (k : ℕ) (hk : k ≤ W.length) :
      (H 1 : X → X)^[k] (W.point 0) = W.point k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih (by omega), hstep k (by omega)]
  have hnone : H 1 (W.point 0) ≠ W.point 0 := fun h =>
    (W.step 0 W.positive).src ((hfix 1 (W.point 0)).mp h)
  have hn : 1 < W.length := by
    by_contra hn
    have hp := W.positive
    have he : W.length = 1 := by omega
    have hc : W.point (0 + 1) = W.point 0 := by simpa only [he, zero_add] using W.closes
    exact hnone ((hstep 0 W.positive).trans hc)
  refine ⟨K, H, W.point 0, W.length, hK, ?_,
    hG.comp (continuous_fst.prodMk (F.continuous.comp continuous_snd)),
    F.symm.continuous.comp hGi, (fun y => h0 (F y)), (fun t y => hOff t (F y)), hfix, hn,
    (hit _ le_rfl).trans W.closes, hnone⟩
  · intro y hy
    obtain ⟨i, _, hi⟩ := hsub hy
    exact ⟨I i, hi⟩

#print axioms realize_closed_disk_pseudoWalk
end CannasHarness.Ch05RealizeMinimalDiskPseudoWalk
