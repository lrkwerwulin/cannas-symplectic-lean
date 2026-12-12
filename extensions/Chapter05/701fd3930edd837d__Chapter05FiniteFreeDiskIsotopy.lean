import CannasHarness.Chapter05NativeDiskPerturbation

/-! Simultaneous moves in finitely many pairwise disjoint free disks.
At every time the modified ambient homeomorphism has precisely the original
fixed points. This is the native local perturbation step, not the Brouwer
periodic orbit or fixed point index conclusion. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05FiniteFreeDiskIsotopy
open Set Function
open Ch05NativeDiskPerturbation

private def chainMoves {ι X : Type*} [TopologicalSpace X] (G : ι → ℝ → X ≃ₜ X)
    (t : ℝ) : List ι → X ≃ₜ X
  | [] => Homeomorph.refl X
  | i :: L => (G i t).trans (chainMoves G t L)

private theorem continuous_chainMoves {ι X : Type*} [TopologicalSpace X]
    (G : ι → ℝ → X ≃ₜ X) (hG : ∀ i, Continuous (fun v : ℝ × X => G i v.1 v.2))
    (L : List ι) : Continuous (fun v : ℝ × X => chainMoves G v.1 L v.2) := by
  induction L with
  | nil => exact continuous_snd
  | cons i L ih =>
    change Continuous (fun v : ℝ × X => chainMoves G v.1 L (G i v.1 v.2))
    exact ih.comp (continuous_fst.prodMk (hG i))

private theorem continuous_chainMoves_symm {ι X : Type*} [TopologicalSpace X]
    (G : ι → ℝ → X ≃ₜ X) (hG : ∀ i, Continuous (fun v : ℝ × X => (G i v.1).symm v.2))
    (L : List ι) : Continuous (fun v : ℝ × X => (chainMoves G v.1 L).symm v.2) := by
  induction L with
  | nil => exact continuous_snd
  | cons i L ih =>
    change Continuous (fun v : ℝ × X => (G i v.1).symm ((chainMoves G v.1 L).symm v.2))
    exact (hG i).comp (continuous_fst.prodMk ih)

private theorem chainMoves_eq_self {ι X : Type*} [TopologicalSpace X]
    (G : ι → ℝ → X ≃ₜ X) {t : ℝ} {x : X} {L : List ι}
    (h : ∀ i ∈ L, G i t x = x) : chainMoves G t L x = x := by
  induction L with
  | nil => rfl
  | cons i L ih =>
    change chainMoves G t L (G i t x) = x
    rw [h i (by simp)]
    exact ih (fun j hj => h j (by simp [hj]))

private theorem supported_move_mem {X : Type*} [TopologicalSpace X] {D : Set X}
    (H : X ≃ₜ X) (h : ∀ y, y ∉ D → H y = y) {y : X} (hy : y ∈ D) :
    H y ∈ D := by
  by_contra hn
  have heq : H y = y := H.injective (h (H y) hn)
  exact hn (heq.symm ▸ hy)

private theorem chainMoves_eq_local {ι X : Type*} [TopologicalSpace X]
    {D : ι → Set X} (hd : Pairwise (Disjoint on D)) (G : ι → ℝ → X ≃ₜ X)
    (hG : ∀ i t x, x ∉ D i → G i t x = x)
    {t : ℝ} {x : X} {i : ι} {L : List ι} (hL : L.Nodup)
    (hi : i ∈ L) (hx : x ∈ D i) :
    chainMoves G t L x = G i t x := by
  induction L with
  | nil => simp at hi
  | cons j L ih =>
    have hnd := List.nodup_cons.mp hL
    by_cases hij : i = j
    · subst j
      change chainMoves G t L (G i t x) = G i t x
      apply chainMoves_eq_self G
      intro k hk
      apply hG
      intro h
      have hki : i ≠ k := fun hk' => hnd.1 (hk' ▸ hk)
      exact Set.disjoint_left.mp (hd hki) (supported_move_mem (G i t) (hG i t) hx) h
    · change chainMoves G t L (G j t x) = G i t x
      have hxj : x ∉ D j := fun hj => Set.disjoint_left.mp (hd hij) hx hj
      rw [hG j t x hxj]
      exact ih hnd.2 ((List.mem_cons.mp hi).resolve_left hij)

/-- Move prescribed point pairs independently in finitely many genuine
free disks while preserving the full fixed-point set of the ambient map. -/
theorem assemble_finite_free_disk_point_moves {ι X : Type*} [TopologicalSpace X] [T2Space X]
    (F : X ≃ₜ X) (D : ι → Set X) (hd : Pairwise (Disjoint on D))
    (ho : ∀ i, IsOpen (D i)) (hfree : ∀ i, Disjoint (F '' D i) (D i))
    (E : ∀ i, D i ≃ₜ (ℝ × ℝ)) (p q : ∀ i, D i)
    (L : List ι) (hL : L.Nodup) :
    ∃ (K : Set X) (G : ℝ → X ≃ₜ X), IsCompact K ∧
      K ⊆ {x | ∃ i ∈ L, x ∈ D i} ∧
      (Continuous (fun v : ℝ × X => G v.1 v.2)) ∧
      (Continuous (fun v : ℝ × X => (G v.1).symm v.2)) ∧
      (∀ x, G 0 x = x) ∧
      (∀ i ∈ L, G 1 (p i).1 = (q i).1) ∧
      (∀ t x, x ∉ K → G t x = x) ∧
      (∀ t x, G t (F x) = x ↔ F x = x) := by
  classical
  choose A H hA hAD hH hHi h0 h1 hOff using
    (fun i : ι => open_disk_compact_point_isotopy (ho i) (E i) (p i) (q i))
  let K : Set X := ⋃ i ∈ L.toFinset, A i
  have hK : IsCompact K := L.toFinset.isCompact_biUnion fun i _ => hA i
  have hsub : K ⊆ {x | ∃ i ∈ L, x ∈ D i} := by
    intro x hx
    simp only [K, Set.mem_iUnion, List.mem_toFinset] at hx
    obtain ⟨i, hi, hx⟩ := hx
    exact ⟨i, hi, hAD i hx⟩
  have hOffD : ∀ i t x, x ∉ D i → H i t x = x :=
    fun i t x hx => hOff i t x (fun ha => hx (hAD i ha))
  refine ⟨K, fun t => chainMoves H t L, hK, hsub, continuous_chainMoves H hH L,
    continuous_chainMoves_symm H hHi L, ?_, ?_, ?_, ?_⟩
  · intro x
    exact chainMoves_eq_self H (fun i _ => h0 i x)
  · intro i hi
    exact (chainMoves_eq_local hd H hOffD hL hi (p i).2).trans (h1 i)
  · intro t x hx
    exact chainMoves_eq_self H fun i hi => hOff i t x (fun ha =>
      hx (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨List.mem_toFinset.mpr hi, ha⟩⟩))
  · intro t x
    by_cases hy : ∃ i ∈ L, F x ∈ D i
    · obtain ⟨i, hi, hxi⟩ := hy
      rw [chainMoves_eq_local hd H hOffD hL hi hxi]
      exact postcompose_supported_free_fix_iff F (H i t) (hfree i) (hOffD i t) x
    · have hz : chainMoves H t L (F x) = F x :=
        chainMoves_eq_self H fun i hi => hOffD i t (F x) (fun he => hy ⟨i, hi, he⟩)
      rw [hz]

#print axioms assemble_finite_free_disk_point_moves
end CannasHarness.Ch05FiniteFreeDiskIsotopy
