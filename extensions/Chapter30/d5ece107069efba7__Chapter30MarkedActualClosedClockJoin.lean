import CannasHarness.Chapter30MarkedActualReversePencil

/-! Derivative gluing at a real closed-clock seam for genuinely
time-dependent supplied trajectories. The two domains can meet
only at the seam; matching derivatives are derived from the
same native field and matching value, not assumed or obtained
from an overlapping autonomous flow group. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 760000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set Filter
open scoped Topology

section Splice
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

def markedClockSplice (b : ℝ) (γ η : ℝ → X) (t : ℝ) : X :=
  if t ≤ b then γ t else η t

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem marked_clock_splice_left {a b : ℝ} (γ η : ℝ → X) :
    EqOn (markedClockSplice b γ η) γ (Icc a b) :=
  fun _ ht => if_pos ht.2

omit [NormedAddCommGroup X] [NormedSpace ℝ X] in
theorem marked_clock_splice_right {b c : ℝ} {γ η : ℝ → X} (hEq : γ b = η b) :
    EqOn (markedClockSplice b γ η) η (Icc b c) := by
  intro t ht
  by_cases h : t ≤ b
  · have he : t = b := le_antisymm h ht.1
    subst t
    rw [markedClockSplice,if_pos le_rfl,hEq]
  · exact if_neg h

/-- Gluing genuinely within the two closed clocks, including
their common endpoint. The derivative at that endpoint is
verified by the derivative-on-union lemma. -/
theorem marked_actual_closed_clock_splice_solves
    {F : X × ℝ → X} {γ η : ℝ → X} {a b c : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c)
    (hγ : markedCurveSolvesOn F γ (Icc a b)) (hη : markedCurveSolvesOn F η (Icc b c))
    (hEq : γ b = η b) :
    markedCurveSolvesOn F (markedClockSplice b γ η) (Icc a c) := by
  let ζ := markedClockSplice b γ η
  have hLeft : EqOn ζ γ (Icc a b) := marked_clock_splice_left γ η
  have hRight : EqOn ζ η (Icc b c) := marked_clock_splice_right hEq
  have hdL (t : ℝ) (ht : t ∈ Icc a b) :
      HasDerivWithinAt ζ (F (ζ t,t)) (Icc a b) t := by
    rw [hLeft ht]
    exact (hγ t ht).congr_of_mem (fun _ hs => hLeft hs) ht
  have hdR (t : ℝ) (ht : t ∈ Icc b c) :
      HasDerivWithinAt ζ (F (ζ t,t)) (Icc b c) t := by
    rw [hRight ht]
    exact (hη t ht).congr_of_mem (fun _ hs => hRight hs) ht
  intro t ht
  rcases lt_trichotomy t b with h | rfl | h
  · have hs : Icc a c ∩ Iio b ⊆ Icc a b := fun _ hs => ⟨hs.1.1,le_of_lt hs.2⟩
    exact (hasDerivWithinAt_inter (Iio_mem_nhds h)).1 ((hdL t ⟨ht.1,h.le⟩).mono hs)
  · rw [← Icc_union_Icc_eq_Icc hab hbc]
    exact (hdL t ⟨hab,le_rfl⟩).union (hdR t ⟨le_rfl,hbc⟩)
  · have hs : Icc a c ∩ Ioi b ⊆ Icc b c := fun _ hs => ⟨le_of_lt hs.2,hs.1.2⟩
    exact (hasDerivWithinAt_inter (Ioi_mem_nhds h)).1 ((hdR t ⟨h.le,ht.2⟩).mono hs)

end Splice

section ActualEvaluation
variable {G : Type*} [Group G] {E N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup N] [NormedSpace ℝ N]
local notation "X" => (E × N)
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "I" => (Icc (0:ℝ) 1)

/-- Clock-compatible supplied pieces agree with the supplied
whole chosen evaluation of the *actual* original marked field.
The second piece starts at the true intermediate clock b, not at
a new zero clock for a falsely autonomous restart. -/
theorem actual_marked_chosen_evaluation_splice
    {R : G →* X ≃L[ℝ] X} {c : X} {r : ℝ} {U : Set X} {B δ : X → Two} {α : X → Cov}
    (H : MarkedInvariantUnitCurveControl R c r (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ U))
    {S : Set X} {Γ : X → ℝ → X} (hS : S ⊆ markedInvariantCurveEntry R c r)
    (hΓ : ∀ p ∈ S, markedUnitCurveSolves (markedRelativeMoserVector B δ α) (Γ p))
    (hInit : ∀ p ∈ S, Γ p 0 = p)
    {p : X} (hp : p ∈ S) {b : ℝ} (hb : b ∈ I) {γ η : ℝ → X}
    (hγ : markedCurveSolvesOn (markedRelativeMoserVector B δ α) γ (Icc 0 b))
    (hη : markedCurveSolvesOn (markedRelativeMoserVector B δ α) η (Icc b 1))
    (h0 : γ 0 = p) (hJoin : γ b = η b) :
    let ζ := markedClockSplice b γ η
    markedUnitCurveSolves (markedRelativeMoserVector B δ α) ζ ∧
      EqOn ζ (Γ p) I ∧
      Γ p b = γ b ∧ Γ p 1 = η 1 ∧
      ∀ t ∈ I, ζ t ∈ markedInvariantCurveMargin R c r := by
  let ζ := markedClockSplice b γ η
  have hL : EqOn ζ γ (Icc 0 b) := marked_clock_splice_left γ η
  have hR : EqOn ζ η (Icc b 1) := marked_clock_splice_right hJoin
  have hζ : markedUnitCurveSolves (markedRelativeMoserVector B δ α) ζ :=
    marked_actual_closed_clock_splice_solves hb.1 hb.2 hγ hη hJoin
  have h0' : ζ 0 = p := (hL ⟨le_rfl,hb.1⟩).trans h0
  have hOn : EqOn ζ (Γ p) I :=
    H.equal_at_one_time hζ (hΓ p hp) (h0'.symm ▸ hS hp) ((hInit p hp).symm ▸ hS hp)
      (s := 0) (by norm_num) (h0'.trans (hInit p hp).symm)
  refine ⟨hζ,hOn,?_,?_,H.trap ζ hζ (h0'.symm ▸ hS hp)⟩
  · exact (hOn hb).symm.trans (hL ⟨hb.1,le_rfl⟩)
  · exact (hOn (right_mem_Icc.2 zero_le_one)).symm.trans (hR ⟨hb.2,le_rfl⟩)

end ActualEvaluation
end Cannas.ActualCoisotropicAffine
