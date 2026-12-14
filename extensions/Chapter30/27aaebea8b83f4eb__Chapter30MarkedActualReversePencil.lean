import CannasHarness.Chapter30MarkedActualAffineClock

/-! The actual signed reversed pencil on the very same affine
comparison window. Its invertible locus is exactly the original
one with reflected time. A supplied forward solution yields a
real reverse solution of this reversed pencil, with the original
trapping proof supplying the domain on the whole closed clock. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 700000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology

variable {E N N' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup N] [NormedSpace ℝ N]
  [NormedAddCommGroup N'] [NormedSpace ℝ N']
local notation "X" => (E × N)
local notation "Y" => (E × N')
local notation "Two" => (X [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Two'" => (Y [⋀^Fin 2]→L[ℝ] ℝ)
local notation "Cov" => (X →L[ℝ] ℝ)
local notation "I" => (Icc (0:ℝ) 1)

def markedReversePencilBase (B δ : X → Two) : X → Two := fun p => B p+δ p

theorem actual_marked_reverse_base_pullback (f : X → Y) (B₀ : X → Two) (B₁ : Y → Two') :
    markedReversePencilBase B₀ (markedTwoDifference f B₀ B₁) = markedTwoPullback f B₁ := by
  funext p
  have he := markedAffinePencil_one_pullback f B₀ B₁ p
  simpa only [markedAffinePencil,one_smul,markedReversePencilBase] using he

theorem marked_reverse_pencil_at_clock (B δ : X → Two) (p : X) (t : ℝ) :
    markedAffinePencil (markedReversePencilBase B δ) (-δ) (p,t) =
      markedAffinePencil B δ (p,1-t) := by
  change B p+δ p+t • (-δ p) = B p+(1-t) • δ p
  rw [smul_neg,sub_smul (1:ℝ) t (δ p),one_smul]
  abel

theorem marked_reverse_flat_at_clock (B δ : X → Two) (p : X) (t : ℝ) :
    markedPencilFlat (markedReversePencilBase B δ) (-δ) (p,t) = markedPencilFlat B δ (p,1-t) :=
  congrArg markedTwoContract (marked_reverse_pencil_at_clock B δ p t)

theorem marked_reverse_pencil_locus_iff (B δ : X → Two) (U : Set X) (p : X) (t : ℝ) :
    (p,t) ∈ markedPencilLocus (markedReversePencilBase B δ) (-δ) U ↔
      (p,1-t) ∈ markedPencilLocus B δ U := by
  constructor
  · intro h
    refine ⟨⟨h.1.1,mem_univ _⟩,?_⟩
    change (markedPencilFlat B δ (p,1-t)).IsInvertible
    have hh : (markedPencilFlat (markedReversePencilBase B δ) (-δ) (p,t)).IsInvertible := h.2
    rwa [marked_reverse_flat_at_clock] at hh
  · intro h
    refine ⟨⟨h.1.1,mem_univ _⟩,?_⟩
    change (markedPencilFlat (markedReversePencilBase B δ) (-δ) (p,t)).IsInvertible
    rw [marked_reverse_flat_at_clock]
    exact h.2

theorem marked_reverse_primitive_exterior (α : X → Cov) (p : X) :
    markedExteriorOne (-α) p = -markedExteriorOne α p := by
  let C : Cov →L[ℝ] (X [⋀^Fin 1]→L[ℝ] ℝ) := markedCovToOne
  let A := ContinuousAlternatingMap.alternatizeUncurryFinCLM (n := 1) ℝ X ℝ
  have he : (⇑C ∘ (-α)) = -(⇑C ∘ α) := by
    funext q
    exact map_neg C (α q)
  change A (fderiv ℝ (⇑C ∘ (-α)) p) = -A (fderiv ℝ (⇑C ∘ α) p)
  rw [he,fderiv_neg,map_neg]

theorem marked_reverse_relative_field_at_clock (B δ : X → Two) (α : X → Cov) (p : X) (t : ℝ) :
    markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α) (p,t) =
      -markedRelativeMoserVector B δ α (p,1-t) := by
  change (markedPencilFlat (markedReversePencilBase B δ) (-δ) (p,t)).inverse (-(-α p)) =
    -(markedPencilFlat B δ (p,1-t)).inverse (-α p)
  rw [marked_reverse_flat_at_clock,map_neg]

theorem marked_reverse_relative_field_eq (B δ : X → Two) (α : X → Cov) :
    markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α) =
      markedReverseClockField (markedRelativeMoserVector B δ α) := by
  funext q
  exact marked_reverse_relative_field_at_clock B δ α q.1 q.2

/-- The reverse of the *supplied* original candidate curve is a
solution of the truly reversed Moser pencil, with the two actual
endpoint values exchanged. No existence statement on new initial
points is extracted from it. -/
theorem actual_marked_reversed_solution {B δ : X → Two} {α : X → Cov} {γ : ℝ → X}
    (hγ : markedUnitCurveSolves (markedRelativeMoserVector B δ α) γ) :
    markedUnitCurveSolves (markedRelativeMoserVector (markedReversePencilBase B δ) (-δ) (-α))
      (markedReverseCurve γ) ∧
      markedReverseCurve γ 0 = γ 1 ∧ markedReverseCurve γ 1 = γ 0 := by
  refine ⟨?_,markedReverseCurve_zero γ,markedReverseCurve_one γ⟩
  rw [marked_reverse_relative_field_eq]
  exact marked_reverse_clock_solves hγ

section ActualDomain
variable {G : Type*} [Group G]
local notation "K" => (Icc (-1:ℝ) 2)

theorem actual_marked_reversed_solution_stays
    {R : G →* X ≃L[ℝ] X} {c : X} {r : ℝ} {U : Set X} {B δ : X → Two} {α : X → Cov}
    (H : MarkedInvariantUnitCurveControl R c r (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ U))
    {γ : ℝ → X} (hγ : markedUnitCurveSolves (markedRelativeMoserVector B δ α) γ)
    (hStart : γ 0 ∈ markedInvariantCurveEntry R c r) :
    ∀ t ∈ I, (markedReverseCurve γ t,t) ∈
      markedPencilLocus (markedReversePencilBase B δ) (-δ) U := by
  intro t ht
  have hT : I ⊆ K := Icc_subset_Icc (by norm_num) (by norm_num)
  have hτ : 1-t ∈ I := markedClockReverse_mem ht
  exact (marked_reverse_pencil_locus_iff B δ U (markedReverseCurve γ t) t).2
    (H.marginJoint ⟨H.trap γ hγ hStart (1-t) hτ,hT hτ⟩)

end ActualDomain
end Cannas.ActualCoisotropicAffine
