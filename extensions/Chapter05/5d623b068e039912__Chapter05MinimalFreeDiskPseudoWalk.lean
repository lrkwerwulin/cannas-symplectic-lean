import CannasHarness.Chapter05FiniteFreeDiskIsotopy

/-! In a shortest closed pseudo-walk off the original fixed points,
an open disk of a pairwise disjoint family receives at most one arrival.
Otherwise the first entry can jump immediately to the second arrival.
This supplies the normalization needed for disjoint local perturbations. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05MinimalFreeDiskPseudoWalk
open Set Function

structure DiskPseudoStep {ι X : Type*} (F : X → X) (D : ι → Set X) (x y : X) : Prop where
  src : F x ≠ x
  dst : F y ≠ y
  move : F x = y ∨ ∃ i, F x ∈ D i ∧ y ∈ D i

structure ClosedDiskPseudoWalk {ι X : Type*} (F : X → X) (D : ι → Set X) where
  length : ℕ
  positive : 0 < length
  point : ℕ → X
  closes : point length = point 0
  step : ∀ k < length, DiskPseudoStep F D (point k) (point (k + 1))

theorem pseudoStep_image_in_disk_iff {ι X : Type*} {F : X → X} {D : ι → Set X}
    (hd : Pairwise (Disjoint on D)) {x y : X} (h : DiskPseudoStep F D x y) (i : ι) :
    F x ∈ D i ↔ y ∈ D i := by
  classical
  rcases h.move with he | ⟨j,hx,hy⟩
  · rw [he]
  · by_cases he : i = j
    · subst j
      exact ⟨fun _ => hy, fun _ => hx⟩
    · exact ⟨fun hxi => False.elim (Set.disjoint_left.mp (hd he) hxi hx),
        fun hyi => False.elim (Set.disjoint_left.mp (hd he) hyi hy)⟩

private theorem shortcut_pseudoWalk {ι X : Type*} {F : X → X} {D : ι → Set X}
    (hd : Pairwise (Disjoint on D)) (W : ClosedDiskPseudoWalk F D) {i : ι} {k l : ℕ}
    (hkl : k < l) (hl : l < W.length)
    (hkD : W.point (k + 1) ∈ D i) (hlD : W.point (l + 1) ∈ D i) :
    ∃ W' : ClosedDiskPseudoWalk F D, W'.length < W.length := by
  let d := l - k
  let n := W.length - d
  let p : ℕ → X := fun j => if j ≤ k then W.point j else W.point (j + d)
  have hd0 : 0 < d := by dsimp [d]; omega
  have hkd : k < n := by dsimp [n, d] at *; omega
  have hnlt : n < W.length := by dsimp only [n]; omega
  have hnd : n + d = W.length := by dsimp only [n]; omega
  have hkd' : k + 1 + d = l + 1 := by dsimp only [d]; omega
  have hclose : p n = p 0 := by
    rw [show p n = W.point (n + d) from if_neg (by omega),
      show p 0 = W.point 0 from if_pos (by omega), hnd, W.closes]
  have hstep : ∀ j < n, DiskPseudoStep F D (p j) (p (j + 1)) := by
    intro j hj
    rcases lt_trichotomy j k with hjk | rfl | hkj
    · rw [show p j = W.point j from if_pos (by omega),
        show p (j + 1) = W.point (j + 1) from if_pos (by omega)]
      exact W.step j (by omega)
    · rw [show p j = W.point j from if_pos (le_refl _),
        show p (j + 1) = W.point (j + 1 + d) from if_neg (by omega), hkd']
      have A := W.step j (by omega)
      have B := W.step l hl
      exact ⟨A.src, B.dst, Or.inr ⟨i, (pseudoStep_image_in_disk_iff hd A i).mpr hkD, hlD⟩⟩
    · rw [show p j = W.point (j + d) from if_neg (by omega),
        show p (j + 1) = W.point (j + 1 + d) from if_neg (by omega),
        show j + 1 + d = (j + d) + 1 by omega]
      exact W.step (j + d) (by omega)
  exact ⟨⟨n, by omega, p, hclose, hstep⟩, hnlt⟩

/-- Actual shortest closed pseudo-walk normal form: at most one use of
every given disjoint disk, counting even moves that were already exact. -/
theorem shortest_closed_disk_pseudoWalk_no_repeat {ι X : Type*} {F : X → X} {D : ι → Set X}
    (hd : Pairwise (Disjoint on D)) (hex : Nonempty (ClosedDiskPseudoWalk F D)) :
    ∃ W : ClosedDiskPseudoWalk F D, ∀ i k l, k < W.length → l < W.length →
      W.point (k + 1) ∈ D i → W.point (l + 1) ∈ D i → k = l := by
  classical
  let P : ℕ → Prop := fun n => ∃ W : ClosedDiskPseudoWalk F D, W.length = n
  have hP : ∃ n, P n := hex.elim fun W => ⟨W.length, W, rfl⟩
  obtain ⟨W, hW⟩ := Nat.find_spec hP
  refine ⟨W, ?_⟩
  intro i k l hk hl hkD hlD
  have hm : ∀ W' : ClosedDiskPseudoWalk F D, ¬ W'.length < W.length := by
    intro W' hs
    have hm' : Nat.find hP ≤ W'.length := Nat.find_min' hP ⟨W', rfl⟩
    omega
  rcases lt_trichotomy k l with h | rfl | h
  · obtain ⟨W', hW'⟩ := shortcut_pseudoWalk hd W h hl hkD hlD
    exact False.elim (hm W' hW')
  · rfl
  · obtain ⟨W', hW'⟩ := shortcut_pseudoWalk hd W h hk hlD hkD
    exact False.elim (hm W' hW')

#print axioms pseudoStep_image_in_disk_iff
#print axioms shortest_closed_disk_pseudoWalk_no_repeat
end CannasHarness.Ch05MinimalFreeDiskPseudoWalk
