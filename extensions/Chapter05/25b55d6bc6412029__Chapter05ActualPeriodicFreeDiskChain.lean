import CannasHarness.Chapter05ActualOpenAnnulusDynamics

/-! The genuine disk-chain step of the Franks proof route. A single actual
lifted disk with returns of both signs gives a periodic free-disk chain by
translations, including the exact iterate witnesses and disk disjointness.
See Richeson--Wiseman (2003), Section 3, Lemma 13. The index implication
from such a chain is not assumed or claimed here. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open Set Function Topology
namespace CannasHarness.Ch05ActualPeriodicFreeDiskChain
open Ch05AnnulusGraphTopology Ch05OppositeTwistLiftCrossing Ch05NativeStripDisk
  Ch05ActualReturningDisks Ch05ActualOpenAnnulusDynamics

structure NativeFreeLiftDisk {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (U : Set ClosedStrip) : Prop where
  open_carrier : IsOpen U
  interior : U ⊆ stripInterior
  disk : Nonempty (U ≃ₜ (ℝ × ℝ))
  deck_disjoint : ∀ k : ℤ, k ≠ 0 → Disjoint U (stripDeck k '' U)
  free : Disjoint (F.toFun '' U) U

def hasDeckReturn {e : ClosedAnnulus → ClosedAnnulus} (F : ActualLift e)
    (U : Set ClosedStrip) (n : ℕ) (k : ℤ) : Prop :=
  ((F.toFun^[n] '' U) ∩ (stripDeck k '' U)).Nonempty

structure PeriodicNativeFreeDiskChain {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) where
  length : ℕ
  length_pos : 0 < length
  disks : ℕ → Set ClosedStrip
  closes : disks length = disks 0
  good : ∀ i ≤ length, NativeFreeLiftDisk F (disks i)
  disjoint_or_same : ∀ i ≤ length, ∀ j ≤ length, disks i = disks j ∨ Disjoint (disks i) (disks j)
  hop : ∀ i < length, ∃ n : ℕ, 0 < n ∧ ((F.toFun^[n] '' disks i) ∩ disks (i + 1)).Nonempty

theorem returning_disk_is_native_free {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {U : Set ClosedStrip} {s : ℤ} (h : IsLiftedReturningDisk F s U) :
    NativeFreeLiftDisk F U :=
  ⟨h.open_carrier, h.interior, h.nativeDisk, h.deck_disjoint, h.free⟩

theorem stripDeck_comp_add (j k : ℤ) (p : ClosedStrip) :
    stripDeck j (stripDeck k p) = stripDeck (j + k) p := by
  apply Prod.ext
  · simp only [stripDeck_apply, Int.cast_add]
    ring
  · rfl

theorem deck_image_image (j k : ℤ) (U : Set ClosedStrip) :
    stripDeck j '' (stripDeck k '' U) = stripDeck (j + k) '' U := by
  rw [image_image]
  exact congrArg (fun f : ClosedStrip → ClosedStrip => f '' U)
    (funext (stripDeck_comp_add j k))

@[simp] theorem stripDeck_zero_image (U : Set ClosedStrip) : stripDeck 0 '' U = U := by
  have h : (stripDeck 0 : ClosedStrip → ClosedStrip) = id := by
    funext p
    simp
  rw [h, image_id]

theorem actual_lift_iterate_deck {e : ClosedAnnulus → ClosedAnnulus}
    (F : ActualLift e) (n : ℕ) (j : ℤ) (p : ClosedStrip) :
    F.toFun^[n] (stripDeck j p) = stripDeck j (F.toFun^[n] p) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      actual_lift_commutes_deck F j _]

/-- Translating an actual return gives a true hop between the actual
translated carriers, with the same positive time and signed deck shift. -/
theorem actual_deck_return_shifted_hop {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {U : Set ClosedStrip} {n : ℕ} {k : ℤ}
    (h : hasDeckReturn F U n k) (j : ℤ) :
    ((F.toFun^[n] '' (stripDeck j '' U)) ∩ (stripDeck (j + k) '' U)).Nonempty := by
  obtain ⟨w, ⟨p, hp, hpw⟩, ⟨q, hq, hqw⟩⟩ := h
  refine ⟨stripDeck j w, ⟨stripDeck j p, ⟨p, hp, rfl⟩, ?_⟩, ⟨q, hq, ?_⟩⟩
  · exact (actual_lift_iterate_deck F n j p).trans (congrArg (stripDeck j) hpw)
  · rw [← stripDeck_comp_add j k q, hqw]

theorem separate_deck_translates {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {U : Set ClosedStrip} (h : NativeFreeLiftDisk F U)
    {j k : ℤ} (hj : j ≠ k) : Disjoint (stripDeck j '' U) (stripDeck k '' U) := by
  rw [Set.disjoint_left]
  rintro w ⟨p, hp, hpw⟩ ⟨q, hq, hqw⟩
  have he : stripDeck j (stripDeck (k - j) q) = stripDeck k q := by
    rw [stripDeck_comp_add, show j + (k - j) = k by omega]
  have hpq : p = stripDeck (k - j) q :=
    (stripDeck j).injective (hpw.trans (hqw.symm.trans he.symm))
  exact Set.disjoint_left.mp (h.deck_disjoint (k - j) (by omega)) hp ⟨q, hq, hpq.symm⟩

theorem shifted_native_free_disk {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {U : Set ClosedStrip} (h : NativeFreeLiftDisk F U)
    (j : ℤ) : NativeFreeLiftDisk F (stripDeck j '' U) := by
  refine ⟨(stripDeck j).isOpenMap _ h.open_carrier, ?_,
    h.disk.elim (fun d => ⟨((stripDeck j).image U).symm.trans d⟩), ?_, ?_⟩
  · rintro p ⟨q, hq, rfl⟩
    exact (show q ∈ stripInterior from h.interior hq)
  · intro k hk
    rw [deck_image_image]
    exact separate_deck_translates h (by omega)
  · rw [Set.disjoint_left]
    rintro w ⟨_, ⟨p, hp, rfl⟩, rfl⟩ ⟨q, hq, he⟩
    rw [actual_lift_commutes_deck F j p] at he
    exact Set.disjoint_left.mp h.free ⟨p, hp, ((stripDeck j).injective he).symm⟩ hq

private def deckOffset (k l i : ℕ) : ℤ :=
  if i ≤ l then (i : ℤ) * (k : ℤ) else (l : ℤ) * (k : ℤ) - ((i : ℤ) - (l : ℤ)) * (l : ℤ)

@[simp] private theorem deckOffset_zero (k l : ℕ) : deckOffset k l 0 = 0 := by
  simp [deckOffset]

private theorem deckOffset_end (k l : ℕ) (hk : 0 < k) : deckOffset k l (l + k) = 0 := by
  have h : ¬ l + k ≤ l := by omega
  rw [deckOffset, if_neg h]
  push_cast
  ring

private theorem deckOffset_rise {k l i : ℕ} (h : i < l) :
    deckOffset k l (i + 1) = deckOffset k l i + (k : ℤ) := by
  rw [deckOffset, if_pos (Nat.succ_le_of_lt h), deckOffset, if_pos h.le]
  push_cast
  ring

private theorem deckOffset_fall {k l i : ℕ} (h : l ≤ i) :
    deckOffset k l (i + 1) = deckOffset k l i + (-(l : ℤ)) := by
  have h' : ¬ i + 1 ≤ l := by omega
  rcases h.eq_or_lt with he | hl
  · subst i
    rw [deckOffset, if_neg h', deckOffset, if_pos le_rfl]
    push_cast
    ring
  · rw [deckOffset, if_neg h', deckOffset, if_neg (not_le.mpr hl)]
    push_cast
    ring

/-- A genuinely lifted free disk with an ordinary return gives the one-hop
closed chain, with its actual nonzero return time. -/
theorem actual_nondeck_return_periodic_disk_chain {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {U : Set ClosedStrip} (hU : NativeFreeLiftDisk F U)
    {n : ℕ} (hn : 0 < n) (hr : hasDeckReturn F U n 0) :
    Nonempty (PeriodicNativeFreeDiskChain F) := by
  refine ⟨⟨1, by decide, fun _ => U, rfl, fun _ _ => hU,
    fun _ _ _ _ => Or.inl rfl, fun _ _ => ⟨n, hn, ?_⟩⟩⟩
  simpa [hasDeckReturn] using hr

/-- The actual rise-then-fall cycle. With positive shifts k and -l,
take l real +k hops then k real -l hops. Every carrier is an actual
deck translate of the original disk, so it is disjoint from any distinct
carrier and free for the same map. -/
theorem actual_mixed_deck_returns_periodic_disk_chain {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {U : Set ClosedStrip} (hU : NativeFreeLiftDisk F U)
    {m n k l : ℕ} (hm : 0 < m) (hn : 0 < n) (hk : 0 < k) (hl : 0 < l)
    (hrp : hasDeckReturn F U m (k : ℤ)) (hrn : hasDeckReturn F U n (-(l : ℤ))) :
    Nonempty (PeriodicNativeFreeDiskChain F) := by
  let D : ℕ → Set ClosedStrip := fun i => stripDeck (deckOffset k l i) '' U
  refine ⟨⟨l + k, by omega, D, ?_, fun i _ => shifted_native_free_disk hU _,
    ?_, ?_⟩⟩
  · dsimp [D]
    rw [deckOffset_end k l hk, deckOffset_zero]
  · intro i _ j _
    by_cases h : deckOffset k l i = deckOffset k l j
    · exact Or.inl (by dsimp [D]; rw [h])
    · exact Or.inr (separate_deck_translates hU h)
  · intro i _
    by_cases h : i < l
    · refine ⟨m, hm, ?_⟩
      dsimp [D]
      rw [deckOffset_rise h]
      exact actual_deck_return_shifted_hop hrp (deckOffset k l i)
    · refine ⟨n, hn, ?_⟩
      dsimp [D]
      rw [deckOffset_fall (le_of_not_gt h)]
      exact actual_deck_return_shifted_hop hrn (deckOffset k l i)

/-- Same original disk with both signs gives a native periodic chain.
All needed topological and first-step freedom of the disk are carried
by the actual signed-return evidence. -/
theorem same_disk_both_signs_periodic_chain {e : ClosedAnnulus → ClosedAnnulus}
    {F : ActualLift e} {U : Set ClosedStrip}
    (hpos : IsLiftedReturningDisk F 1 U) (hneg : IsLiftedReturningDisk F (-1) U) :
    Nonempty (PeriodicNativeFreeDiskChain F) := by
  obtain ⟨m, k, hm, hk, hp⟩ := hpos.returns
  obtain ⟨n, j, hn, hj, hq⟩ := hneg.returns
  have hk' : 0 < k := by simpa using hk
  have hj' : j < 0 := by simpa using hj
  let K := k.toNat
  let L := (-j).toNat
  have hK : (K : ℤ) = k := Int.toNat_of_nonneg hk'.le
  have hL : (L : ℤ) = -j := Int.toNat_of_nonneg (by omega)
  have hKpos : 0 < K := by omega
  have hLpos : 0 < L := by omega
  apply actual_mixed_deck_returns_periodic_disk_chain (returning_disk_is_native_free hpos)
    hm hn hKpos hLpos
  · rwa [hK]
  · rw [hL, neg_neg]
    exact hq

#print axioms separate_deck_translates
#print axioms shifted_native_free_disk
#print axioms actual_deck_return_shifted_hop
#print axioms actual_nondeck_return_periodic_disk_chain
#print axioms actual_mixed_deck_returns_periodic_disk_chain
#print axioms same_disk_both_signs_periodic_chain
end CannasHarness.Ch05ActualPeriodicFreeDiskChain
