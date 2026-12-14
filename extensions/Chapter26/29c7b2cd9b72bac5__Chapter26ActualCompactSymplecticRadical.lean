import CannasHarness.Chapter26ActualCompactSymplecticPerfect
import CannasHarness.Chapter26ActualCompactSymplecticTracePairing

/-! The genuine solvable radical of the native compact quaternionic symplectic matrix
Lie algebra vanishes. This is proved via its definite invariant pairing,
not by the logically insufficient assumption of perfectness alone. -/

open Set

noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace CannasHarness.Smooth.Ch26CompactSymplectic

variable {n : Type*} [Fintype n]

theorem sp_center_zero [DecidableEq n]
    (Z : ActualSp n) (hZ : ∀ A : ActualSp n, ⁅A,Z⁆ = 0) : Z = 0 := by
  have h : spBracketSpan n ≤ LinearMap.ker (spPairingWith Z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨A,B⟩,rfl⟩
    change spTracePairing ⁅A,B⁆ Z = 0
    rw [sp_trace_pairing_invariant, hZ]
    simp [spTracePairing]
  rw [sp_perfect (n := n)] at h
  exact sp_trace_pairing_definite Z (h (Submodule.mem_top (x := Z)))

/-- True real vector subspaces invariant under the native Lie bracket. -/
def IsSpLieIdeal (S : Submodule ℝ (ActualSp n)) : Prop :=
  ∀ A B : ActualSp n, B ∈ S → ⁅A,B⁆ ∈ S

/-- The first derived ideal is the span of the actual same-ideal commutators. -/
def spIdealsDerived (S : Submodule ℝ (ActualSp n)) : Submodule ℝ (ActualSp n) :=
  Submodule.span ℝ (Set.range (fun AB : S × S => ⁅(AB.1 : ActualSp n),(AB.2 : ActualSp n)⁆))

private theorem sp_derived_contains {S : Submodule ℝ (ActualSp n)}
    {A B : ActualSp n} (hA : A ∈ S) (hB : B ∈ S) : ⁅A,B⁆ ∈ spIdealsDerived S :=
  Submodule.subset_span ⟨(⟨A,hA⟩,⟨B,hB⟩),rfl⟩

private def spAdjoint (A : ActualSp n) : ActualSp n →ₗ[ℝ] ActualSp n where
  toFun B := ⁅A,B⁆
  map_add' B C := lie_add A B C
  map_smul' r B := lie_smul r A B

theorem sp_derived_is_ideal {S : Submodule ℝ (ActualSp n)} (hS : IsSpLieIdeal S) :
    IsSpLieIdeal (spIdealsDerived S) := by
  intro A B hB
  let D := spIdealsDerived S
  have e : D ≤ D.comap (spAdjoint A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨X,Y⟩,rfl⟩
    change ⁅A,⁅X.1,Y.1⁆⁆ ∈ D
    rw [leibniz_lie]
    exact D.add_mem (sp_derived_contains (hS A X.1 X.2) Y.2)
      (sp_derived_contains X.2 (hS A Y.1 Y.2))
  exact e hB

/-- The literal iterated bracket-span derived series. -/
def spIdealDerivedSeries : ℕ → Submodule ℝ (ActualSp n) → Submodule ℝ (ActualSp n)
  | 0, S => S
  | k + 1, S => spIdealDerivedSeries k (spIdealsDerived S)

def IsSpSolvable (S : Submodule ℝ (ActualSp n)) : Prop :=
  ∃ k, spIdealDerivedSeries k S = ⊥

/-- For an abelian actual ideal, every action on it is zero, by applying the
positive invariant pairing to the square of a bracket inside that ideal. -/
theorem sp_abelian_ideal_zero [DecidableEq n]
    (S : Submodule ℝ (ActualSp n)) (hS : IsSpLieIdeal S)
    (ha : ∀ A B : ActualSp n, A ∈ S → B ∈ S → ⁅A,B⁆ = 0) : S = ⊥ := by
  apply eq_bot_iff.mpr
  intro Z hZ
  rw [Submodule.mem_bot]
  apply sp_center_zero
  intro A
  have hB : ⁅Z,A⁆ ∈ S := by
    rw [← lie_skew Z A]
    exact S.neg_mem (hS A Z hZ)
  have hz : spTracePairing ⁅Z,A⁆ ⁅Z,A⁆ = 0 := by
    rw [sp_trace_pairing_invariant, ha Z ⁅Z,A⁆ hZ hB]
    simp [spTracePairing]
  rw [← lie_skew A Z, sp_trace_pairing_definite _ hz, neg_zero]

theorem sp_solvable_ideal_zero [DecidableEq n]
    (S : Submodule ℝ (ActualSp n)) (hS : IsSpLieIdeal S) (hsol : IsSpSolvable S) : S = ⊥ := by
  obtain ⟨k,hk⟩ := hsol
  induction k generalizing S with
  | zero => exact hk
  | succ k ih =>
    have e := ih (spIdealsDerived S) (sp_derived_is_ideal hS) hk
    apply sp_abelian_ideal_zero S hS
    intro A B hA hB
    have m := sp_derived_contains hA hB
    rwa [e, Submodule.mem_bot] at m

/-- The ordinary radical, as the supremum of every solvable native Lie ideal. -/
def spSolvableRadical (n : Type*) [Fintype n] : Submodule ℝ (ActualSp n) :=
  sSup {S | IsSpLieIdeal S ∧ IsSpSolvable S}

theorem sp_radical_zero [DecidableEq n] :
    spSolvableRadical n = ⊥ := by
  apply eq_bot_iff.mpr
  apply sSup_le
  rintro S ⟨hS,hsol⟩
  exact le_of_eq (sp_solvable_ideal_zero S hS hsol)

end CannasHarness.Smooth.Ch26CompactSymplectic


#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.sp_center_zero
#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.sp_solvable_ideal_zero
#print axioms CannasHarness.Smooth.Ch26CompactSymplectic.sp_radical_zero
