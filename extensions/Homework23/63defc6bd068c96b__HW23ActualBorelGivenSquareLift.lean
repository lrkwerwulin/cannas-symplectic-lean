import CannasHarness.HW23ActualBorelSquareStair

/-! HW23(2c), footnote 20. Prescribed continuous lifting of one actual parameter
square, with its bottom and left fixed, by a finite subordinate chart grid. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 430000

noncomputable section
open Set Function Topology Bundle
open scoped unitInterval

namespace CannasHarness.Smooth.HW23ActualBorelGivenSquareLift

open CannasHarness.Smooth.HW23ActualLocalBorel
open CannasHarness.Smooth.HW23ActualStockBorelBundle
open CannasHarness.Smooth.HW23ActualBorelSquareCell
open CannasHarness.Smooth.HW23ActualBorelSquareStair

/-- Literal inclusion of the entire prescribed bottom and left. -/
def givenSquareEntryIncl : C(squareGlobalEntry,I × I) :=
  ⟨Subtype.val,continuous_subtype_val⟩

def givenSquareEntryStairIncl (a c d : I) : C(squareGlobalEntry,squareClockStair a c d) :=
  squareClosedSubsetIncl (fun _ h ↦ Or.inr (Or.inr h))

section Mesh

variable {B F Z : Type*} [TopologicalSpace B] [TopologicalSpace F] [TopologicalSpace Z]
  {p : Z → B} {ι : Type*}

/-- Two genuine finite inductions: attach every cell in a row, keep the prescribed
sides in the actual domain throughout, then pass to the next row. The terminal result
has the original square as its domain and not a reparameterized grid. -/
theorem exists_genuineSquareLift_subordinateMesh (T : ι → Trivialization F p)
    (H : C(I × I,B)) (L : C(squareGlobalEntry,Z)) (hL : ∀ q, p (L q) = H q.val)
    (t : ℕ → I) (hstart : t 0 = 0) (hmono : Monotone t) (N : ℕ) (hfinish : t N = 1)
    (hmesh : ∀ n m, n < N → m < N → ∃ i,
      ∀ z : squareClockCell (t m) (t (m+1)) (t n) (t (n+1)), H z.val ∈ (T i).baseSet) :
    ∃ M : C(I × I,Z), (∀ z, p (M z) = H z) ∧ M.comp givenSquareEntryIncl = L := by
  let Adv (a c d : I) := ∃ K : C(squareClockStair a c d,Z),
    (∀ z, p (K z) = H z.val) ∧
      ∀ q : squareGlobalEntry, K (givenSquareEntryStairIncl a c d q) = L q
  have row : ∀ n ≤ N, Adv (t 0) (t n) (t (n+1)) := by
    intro n
    induction n with
    | zero =>
      intro _
      have hEq : squareClockStair (t 0) (t 0) (t (0+1)) = squareGlobalEntry := by
        rw [hstart]
        exact squareClockStair_start _
      let K := L.comp (squareClosedSubsetIncl hEq.subset)
      refine ⟨K,fun z ↦ hL (squareClosedSubsetIncl hEq.subset z),?_⟩
      intro q
      rfl
    | succ n ih =>
      intro hn
      obtain ⟨K,hK,hKeep⟩ := ih (Nat.le_of_succ_le hn)
      have col : ∀ m ≤ N, Adv (t m) (t n) (t (n+1)) := by
        intro m
        induction m with
        | zero =>
          intro _
          exact ⟨K,hK,hKeep⟩
        | succ m im =>
          intro hm
          obtain ⟨R,hR,hRKeep⟩ := im (Nat.le_of_succ_le hm)
          obtain ⟨i,hi⟩ := hmesh n m (Nat.lt_of_succ_le hn) (Nat.lt_of_succ_le hm)
          have hstepX : t m ≤ t (m+1) := hmono (Nat.le_succ m)
          have hstepY : t n ≤ t (n+1) := hmono (Nat.le_succ n)
          obtain ⟨S,hS,hSext⟩ := squareClockStair_advance (T i) hstepX hstepY H R hR hi
          refine ⟨S,hS,?_⟩
          intro q
          exact (DFunLike.congr_fun hSext (givenSquareEntryStairIncl (t m) (t n) (t (n+1)) q)).trans
            (hRKeep q)
      obtain ⟨R,hR,hRKeep⟩ := col N le_rfl
      have hEq : squareClockStair (t N) (t n) (t (n+1)) =
          squareClockStair (t 0) (t (n+1)) (t (n+1+1)) := by
        rw [hfinish,hstart]
        exact squareClockStair_next_row (hmono (Nat.le_succ n))
      refine ⟨R.comp (squareClosedSubsetIncl hEq.symm.subset),
        fun z ↦ hR (squareClosedSubsetIncl hEq.symm.subset z),fun q ↦ hRKeep q⟩
  obtain ⟨R,hR,hRKeep⟩ := row N le_rfl
  have hFull : squareClockStair (t 0) (t N) (t (N+1)) = univ := by
    rw [hfinish]
    exact squareClockStair_finished _ _
  let F : C(I × I,squareClockStair (t 0) (t N) (t (N+1))) :=
    ⟨fun z ↦ ⟨z, hFull.symm ▸ mem_univ z⟩,continuous_id.subtype_mk _⟩
  refine ⟨R.comp F,fun z ↦ hR (F z),?_⟩
  ext q
  exact hRKeep q

/-- A genuine chart cover of the image of a single square suffices. Compactness
of the actual parameter square gives the stock closed subordinate grid. -/
theorem exists_genuineTrivialization_givenSquareLift (T : ι → Trivialization F p)
    (H : C(I × I,B)) (L : C(squareGlobalEntry,Z)) (hL : ∀ q, p (L q) = H q.val)
    (hc : ∀ q : I × I, ∃ i, H q ∈ (T i).baseSet) :
    ∃ M : C(I × I,Z), (∀ z, p (M z) = H z) ∧ M.comp givenSquareEntryIncl = L := by
  obtain ⟨t,h0,ht,⟨N,hN⟩,hsub⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval_prod_self
      (c := fun i ↦ H ⁻¹' (T i).baseSet)
      (fun i ↦ (T i).open_baseSet.preimage H.continuous)
      (fun q _ ↦ mem_iUnion.mpr (hc q))
  refine exists_genuineSquareLift_subordinateMesh T H L hL t h0 ht N (hN N le_rfl) ?_
  intro n m _ _
  obtain ⟨i,hi⟩ := hsub m n
  exact ⟨i,fun z ↦ hi z.property⟩

end Mesh

section Actual

variable (G P E : Type*) [AddGroup G] [AddAction G P] [AddAction G E]
  [TopologicalSpace P] [TopologicalSpace E] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [ContinuousVAdd G P] [ContinuousVAdd G E]
  {ι : Type*} (opens : ι → Set (OrbitSpace G P))
  (charts : ∀ i, PrincipalOpenCoordinates G P (opens i))
  (covers : ∀ b, ∃ i, b ∈ opens i)

include opens charts covers in
/-- The same actual Borel projection lifts the entire original unit square,
preserving the complete prescribed bottom and left lift. No general HLP
or continuity as a function of choices is asserted. -/
theorem actualBorelProjection_lift_given_square
    (H : C(I × I,OrbitSpace G P)) (L : C(squareGlobalEntry,BorelSpace G P E))
    (hL : ∀ q, borelProjection G P E (L q) = H q.val) :
    ∃ M : C(I × I,BorelSpace G P E),
      (∀ z, borelProjection G P E (M z) = H z) ∧ M.comp givenSquareEntryIncl = L :=
  exists_genuineTrivialization_givenSquareLift
    (fun i ↦ actualBorelTrivialization G P E (charts i)) H L hL (fun q ↦ covers (H q))

end Actual

#print axioms givenSquareEntryStairIncl
#print axioms exists_genuineSquareLift_subordinateMesh
#print axioms exists_genuineTrivialization_givenSquareLift
#print axioms actualBorelProjection_lift_given_square
end CannasHarness.Smooth.HW23ActualBorelGivenSquareLift
