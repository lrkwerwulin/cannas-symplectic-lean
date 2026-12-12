import CannasHarness.Chapter05OriginalTwistPeriodicDiskChain
import CannasHarness.Chapter05RealizeMinimalDiskPseudoWalk
import Mathlib.Logic.Relation

/-! The native periodic free-disk chain of the original lift is converted
to a genuine periodic orbit of a compact interior perturbation. The
original lift's fixed set is unchanged at each time. This supplies the
next step of the topological argument, not a nonzero index conclusion. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05OriginalTwistActualPerturbedOrbit
open Set Function Relation MeasureTheory Topology unitInterval
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05ActualOpenAnnulusDynamics
  Ch05CanonicalClosedAnnulusIntersection Ch05NativeStripDisk
  Ch05ActualPeriodicFreeDiskChain Ch05OriginalTwistPeriodicDiskChain
  Ch05MinimalFreeDiskPseudoWalk Ch05RealizeMinimalDiskPseudoWalk

private theorem relation_chain_numbered {X : Type*} {S : X → X → Prop} {a b : X}
    (h : TransGen S a b) :
    ∃ (n : ℕ) (_ : 0 < n) (p : ℕ → X), p 0 = a ∧ p n = b ∧
      ∀ j < n, S (p j) (p (j + 1)) := by
  induction h with
  | @single b hab =>
    let p : ℕ → X := fun j => if j = 0 then a else b
    refine ⟨1, by decide, p, by simp [p], by simp [p], ?_⟩
    intro j hj
    have hj' : j = 0 := by omega
    subst j
    simpa [p] using hab
  | @tail b c _ hbc ih =>
    obtain ⟨n, hn, p, h0, h1, hs⟩ := ih
    let q : ℕ → X := fun j => if j ≤ n then p j else c
    refine ⟨n + 1, by omega, q, by simp [q, h0],
      if_neg (by omega), ?_⟩
    intro j hj
    by_cases hjn : j < n
    · simpa [q, hjn.le, show j + 1 ≤ n by omega] using hs j hjn
    · have he : j = n := by omega
      subst j
      simpa [q, h1, show ¬ n + 1 ≤ n by omega] using hbc

private theorem iterate_nonfixed {X : Type*} (f : X → X) (hinj : Injective f)
    {x : X} (hx : f x ≠ x) (n : ℕ) : f (f^[n] x) ≠ f^[n] x := by
  intro h
  apply hx
  apply hinj.iterate n
  rw [← iterate_succ_apply, iterate_succ_apply']
  exact h

private theorem true_steps_until {X ι : Type*} (f : X → X) (hf : Injective f)
    (D : ι → Set X) {x : X} (hx : f x ≠ x) (n : ℕ) :
    ReflTransGen (DiskPseudoStep f D) x (f^[n] x) := by
  induction n with
  | zero => exact ReflTransGen.refl
  | succ n ih =>
    rw [iterate_succ_apply']
    exact ih.tail ⟨iterate_nonfixed f hf hx n,
      (by simpa only [iterate_succ_apply'] using iterate_nonfixed f hf hx (n + 1)),
      Or.inl rfl⟩

private theorem free_disk_point_nonfixed {X : Type*} {f : X → X} {U : Set X}
    (h : Disjoint (f '' U) U) {p : X} (hp : p ∈ U) : f p ≠ p := by
  intro he
  exact Set.disjoint_left.mp h ⟨p, hp, he⟩ hp

private theorem periodic_native_chain_gives_closed_pseudoWalk
    {e : ClosedAnnulus → ClosedAnnulus} {F : ActualLift e}
    (hf : Injective F.toFun) (C : PeriodicNativeFreeDiskChain F) :
    let J := {U : Set ClosedStrip // ∃ i ≤ C.length, U = C.disks i}
    Nonempty (ClosedDiskPseudoWalk F.toFun (fun j : J => j.1)) := by
  classical
  let J := {U : Set ClosedStrip // ∃ i ≤ C.length, U = C.disks i}
  let D : J → Set ClosedStrip := Subtype.val
  let S := DiskPseudoStep F.toFun D
  have hh (i : Fin C.length) :
      ∃ x ∈ C.disks i.val, ∃ m : ℕ, 0 < m ∧ F.toFun^[m] x ∈ C.disks (i.val + 1) := by
    obtain ⟨m, hm, y, ⟨x, hx, rfl⟩, hy⟩ := C.hop i.val i.isLt
    exact ⟨x, hx, m, hm, hy⟩
  choose a ha m hm hret using hh
  let p : ℕ → ClosedStrip := fun i =>
    if hi : i < C.length then a ⟨i, hi⟩ else a ⟨0, C.length_pos⟩
  have hp (i : ℕ) (hi : i ≤ C.length) : p i ∈ C.disks i := by
    by_cases h : i < C.length
    · simpa only [p, dif_pos h] using ha ⟨i, h⟩
    · have he : i = C.length := by omega
      subst i
      simpa only [p, dif_neg h, C.closes] using ha ⟨0, C.length_pos⟩
  have hcycle : p C.length = p 0 := by simp [p, C.length_pos]
  have step (i : ℕ) (hi : i < C.length) : TransGen S (p i) (p (i + 1)) := by
    let j : Fin C.length := ⟨i, hi⟩
    let U : J := ⟨C.disks (i + 1), i + 1, by omega, rfl⟩
    let n : ℕ := m j - 1
    have hn : n + 1 = m j := by have := hm j; dsimp [n]; omega
    have hp0 : F.toFun (p i) ≠ p i :=
      free_disk_point_nonfixed (C.good i hi.le).free (hp i hi.le)
    have hp1 : F.toFun (p (i + 1)) ≠ p (i + 1) :=
      free_disk_point_nonfixed (C.good (i + 1) (by omega)).free (hp _ (by omega))
    have hret' : F.toFun (F.toFun^[n] (p i)) ∈ D U := by
      rw [← iterate_succ_apply' F.toFun n (p i), show n.succ = m j from hn]
      simpa only [p, dif_pos hi, D, U, j] using hret j
    exact TransGen.tail' (true_steps_until F.toFun hf D hp0 n)
      ⟨iterate_nonfixed F.toFun hf hp0 n, hp1, Or.inr ⟨U, hret', hp _ (by omega)⟩⟩
  have H : ∀ k ≤ C.length, 0 < k → TransGen S (p 0) (p k) := by
    intro k
    induction k with
    | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
    | succ k ih =>
      intro hk _
      have hnew := step k (by omega)
      by_cases h0 : k = 0
      · simpa only [h0] using hnew
      · exact (ih (by omega) (by omega)).trans hnew
  have hc : TransGen S (p 0) (p 0) := hcycle ▸ H _ le_rfl C.length_pos
  obtain ⟨N, hN, z, hz0, hzN, hstep⟩ := relation_chain_numbered hc
  exact ⟨⟨N, hN, z, hzN.trans hz0.symm, hstep⟩⟩

/-- Actual compact interior perturbation of the same original strip lift.
It realizes a nonfixed periodic orbit and does not change any fixed
point at any time. No preservation of deck equivariance under the
compact perturbation is asserted or needed. -/
theorem actual_chain_realizes_interior_perturbed_periodic_orbit
    (e : ClosedAnnulus ≃ₜ ClosedAnnulus) (F : ActualLift e)
    (C : PeriodicNativeFreeDiskChain F) :
    ∃ (K : Set ClosedStrip) (H : ℝ → ClosedStrip ≃ₜ ClosedStrip) (x : ClosedStrip) (n : ℕ),
      IsCompact K ∧ K ⊆ stripInterior ∧
      (Continuous (fun v : ℝ × ClosedStrip => H v.1 v.2)) ∧
      (Continuous (fun v : ℝ × ClosedStrip => (H v.1).symm v.2)) ∧
      (∀ y, H 0 y = F.toFun y) ∧ (∀ t y, F.toFun y ∉ K → H t y = F.toFun y) ∧
      (∀ t y, H t y = y ↔ F.toFun y = y) ∧
      1 < n ∧ (H 1 : ClosedStrip → ClosedStrip)^[n] x = x ∧ H 1 x ≠ x := by
  classical
  let f := actualLiftHomeomorph e F
  let J := {U : Set ClosedStrip // ∃ i ≤ C.length, U = C.disks i}
  let D : J → Set ClosedStrip := Subtype.val
  have hd : Pairwise (Disjoint on D) := by
    intro u v huv
    obtain ⟨i, hi, he⟩ := u.2
    obtain ⟨j, hj, hf⟩ := v.2
    change Disjoint (u : Set ClosedStrip) (v : Set ClosedStrip)
    rw [he, hf]
    exact (C.disjoint_or_same i hi j hj).resolve_left
      (fun h => huv (Subtype.ext (he.trans (h.trans hf.symm))))
  have hD (i : J) : NativeFreeLiftDisk F (D i) := by
    obtain ⟨j, hj, hJ⟩ := i.2
    change NativeFreeLiftDisk F i.1
    rw [hJ]
    exact C.good j hj
  obtain ⟨K, H, x, n, hK, hKI, ha, hb, h0, hOff, hfix, hn, hper, hne⟩ :=
    realize_closed_disk_pseudoWalk f D hd (fun i => (hD i).open_carrier) (fun i => (hD i).free)
      (fun i => Classical.choice (hD i).disk) (periodic_native_chain_gives_closed_pseudoWalk f.injective C)
  refine ⟨K, H, x, n, hK, ?_, ha, hb, h0, hOff, hfix, hn, hper, hne⟩
  intro y hy
  obtain ⟨i, hi⟩ := hKI hy
  exact (hD i).interior hi

def stripCoordinates (x : ClosedStrip) : ℝ × ℝ := (x.1, x.2)

private theorem stripCoordinates_injective : Injective stripCoordinates := by
  intro x y h
  have hx : x.1 = y.1 := congrArg (fun p : ℝ × ℝ => p.1) h
  have hy : (x.2 : ℝ) = (y.2 : ℝ) := congrArg (fun p : ℝ × ℝ => p.2) h
  exact Prod.ext hx (Subtype.ext hy)

private theorem continuous_stripCoordinates : Continuous stripCoordinates :=
  continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

/-- Every loop avoiding the exact old fixed set has a continuous
displacement-loop comparison throughout such an isotopy, still avoiding
zero and preserving the loop endpoints at every time. -/
theorem fixed_set_preserving_strip_isotopy_displacement_loops
    (F : ClosedStrip → ClosedStrip) (H : ℝ → ClosedStrip ≃ₜ ClosedStrip)
    (hH : Continuous (fun v : ℝ × ClosedStrip => H v.1 v.2))
    (hfix : ∀ t y, H t y = y ↔ F y = y) (γ : C(I, ClosedStrip))
    (hloop : γ 0 = γ 1) (hne : ∀ s, F (γ s) ≠ γ s) :
    ∃ D : C(I × I, {v : ℝ × ℝ // v ≠ 0}),
      (∀ t s, (D (t, s)).1 = stripCoordinates (H t (γ s)) - stripCoordinates (γ s)) ∧
      (∀ t, D (t, 0) = D (t, 1)) := by
  let V : I × I → ℝ × ℝ := fun v =>
    stripCoordinates (H v.1 (γ v.2)) - stripCoordinates (γ v.2)
  have hγ : Continuous (fun v : I × I => γ v.2) := γ.continuous.comp continuous_snd
  have hV : Continuous V :=
    (continuous_stripCoordinates.comp
      (hH.comp ((continuous_subtype_val.comp continuous_fst).prodMk hγ))).sub
        (continuous_stripCoordinates.comp hγ)
  have hNZ (v : I × I) : V v ≠ 0 :=
    sub_ne_zero.mpr (fun he =>
      hne v.2 ((hfix v.1 (γ v.2)).mp (stripCoordinates_injective he)))
  refine ⟨⟨fun v => ⟨V v, hNZ v⟩, hV.subtype_mk hNZ⟩, fun _ _ => rfl, ?_⟩
  intro t
  apply Subtype.ext
  change stripCoordinates (H t (γ 0)) - stripCoordinates (γ 0) =
    stripCoordinates (H t (γ 1)) - stripCoordinates (γ 1)
  rw [hloop]

#print axioms actual_chain_realizes_interior_perturbed_periodic_orbit
#print axioms fixed_set_preserving_strip_isotopy_displacement_loops
end CannasHarness.Ch05OriginalTwistActualPerturbedOrbit
