import CannasHarness.Chapter05NativeTranslationArcAtPeriodicPoint

/-! Actual least returning iterate and first contact parameter along its
image of the simple translation arc. This is the input to the classical
Jordan loop construction, not the constructed Jordan loop or its index. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Ch05FirstContactTranslationArc
open Set Function Topology unitInterval
open Ch05LiteralStripPlaneExtension Ch05NativeTranslationArcAtPeriodicPoint

structure FirstArcContact (f : Plane ≃ₜ Plane) {p : Plane} (α : Path p (f p)) where
  iterate : ℕ
  iterate_ge_two : 2 ≤ iterate
  entry : I
  hits : (f : Plane → Plane)^[iterate] (α entry) ∈ range α
  no_earlier_parameter : ∀ t : I, t < entry → (f : Plane → Plane)^[iterate] (α t) ∉ range α
  disjoint_earlier_iterate : ∀ k, 2 ≤ k → k < iterate →
    Disjoint (range α) ((f : Plane → Plane)^[k] '' range α)

/-- An actual periodic point on the path forces an iterate at least two
that returns to it. Pick the least such iterate and the least point on
its parameterized path by compactness. -/
theorem first_contact_from_actual_periodic_point (f : Plane ≃ₜ Plane)
    {p : Plane} (α : Path p (f p)) {m : Plane} (hm : m ∈ range α)
    {n : ℕ} (hn : 1 < n) (hper : (f : Plane → Plane)^[n] m = m) :
    Nonempty (FirstArcContact f α) := by
  classical
  let P : ℕ → Prop := fun k => 2 ≤ k ∧ ∃ t : I, (f : Plane → Plane)^[k] (α t) ∈ range α
  have hP : ∃ k, P k := by
    obtain ⟨s, hs⟩ := hm
    refine ⟨n, by omega, s, ?_⟩
    rw [hs, hper]
    exact ⟨s, hs⟩
  let k := Nat.find hP
  have hk : P k := Nat.find_spec hP
  let T : Set I := {t | (f : Plane → Plane)^[k] (α t) ∈ range α}
  have hTcompact : IsCompact T :=
    ((isCompact_range α.continuous).isClosed.preimage ((f.continuous.iterate k).comp α.continuous)).isCompact
  have hTne : T.Nonempty := hk.2
  obtain ⟨t, ht, hmin⟩ := hTcompact.exists_isMinOn hTne continuous_id.continuousOn
  refine ⟨⟨k, hk.1, t, ht, ?_, ?_⟩⟩
  · intro s hs h
    exact (not_le_of_gt hs) (hmin h)
  · intro j hj hjk
    rw [Set.disjoint_left]
    rintro x hx ⟨q, ⟨v, rfl⟩, hq⟩
    have hJ : P j := ⟨hj, v, hq.symm ▸ hx⟩
    exact (not_le_of_gt hjk) (Nat.find_min' hP hJ)

#print axioms first_contact_from_actual_periodic_point
end CannasHarness.Ch05FirstContactTranslationArc
