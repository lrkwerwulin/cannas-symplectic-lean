import CannasHarness.Chapter26ActualSpecialUnitaryPerfect
import CannasHarness.Chapter26ActualSpecialUnitaryTracePairing

/-! The genuine solvable radical of the native special-unitary matrix
Lie algebra vanishes. This is proved via its definite invariant pairing,
not by the logically insufficient assumption of perfectness alone. -/

open Set

namespace CannasHarness.Smooth.Ch26SpecialUnitary

variable {n : Type*} [Fintype n]

theorem su_center_zero [DecidableEq n] (hsize : 1 < Fintype.card n)
    (Z : ActualSU n) (hZ : ∀ A : ActualSU n, ⁅A,Z⁆ = 0) : Z = 0 := by
  have h : suBracketSpan n ≤ LinearMap.ker (suPairingWith Z) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨A,B⟩,rfl⟩
    change suTracePairing ⁅A,B⁆ Z = 0
    rw [su_trace_pairing_invariant, hZ]
    simp [suTracePairing]
  rw [su_perfect hsize] at h
  exact su_trace_pairing_definite Z (h (Submodule.mem_top (x := Z)))

/-- True real vector subspaces invariant under the native Lie bracket. -/
def IsSULieIdeal (S : Submodule ℝ (ActualSU n)) : Prop :=
  ∀ A B : ActualSU n, B ∈ S → ⁅A,B⁆ ∈ S

/-- The first derived ideal is the span of the actual same-ideal commutators. -/
def suIdealsDerived (S : Submodule ℝ (ActualSU n)) : Submodule ℝ (ActualSU n) :=
  Submodule.span ℝ (Set.range (fun AB : S × S => ⁅(AB.1 : ActualSU n),(AB.2 : ActualSU n)⁆))

private theorem su_derived_contains {S : Submodule ℝ (ActualSU n)}
    {A B : ActualSU n} (hA : A ∈ S) (hB : B ∈ S) : ⁅A,B⁆ ∈ suIdealsDerived S :=
  Submodule.subset_span ⟨(⟨A,hA⟩,⟨B,hB⟩),rfl⟩

private def suAdjoint (A : ActualSU n) : ActualSU n →ₗ[ℝ] ActualSU n where
  toFun B := ⁅A,B⁆
  map_add' B C := lie_add A B C
  map_smul' r B := lie_smul r A B

theorem su_derived_is_ideal {S : Submodule ℝ (ActualSU n)} (hS : IsSULieIdeal S) :
    IsSULieIdeal (suIdealsDerived S) := by
  intro A B hB
  let D := suIdealsDerived S
  have e : D ≤ D.comap (suAdjoint A) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨X,Y⟩,rfl⟩
    change ⁅A,⁅X.1,Y.1⁆⁆ ∈ D
    rw [leibniz_lie]
    exact D.add_mem (su_derived_contains (hS A X.1 X.2) Y.2)
      (su_derived_contains X.2 (hS A Y.1 Y.2))
  exact e hB

/-- The literal iterated bracket-span derived series. -/
def suIdealDerivedSeries : ℕ → Submodule ℝ (ActualSU n) → Submodule ℝ (ActualSU n)
  | 0, S => S
  | k + 1, S => suIdealDerivedSeries k (suIdealsDerived S)

def IsSUSolvable (S : Submodule ℝ (ActualSU n)) : Prop :=
  ∃ k, suIdealDerivedSeries k S = ⊥

/-- For an abelian actual ideal, every action on it is zero, by applying the
positive invariant pairing to the square of a bracket inside that ideal. -/
theorem su_abelian_ideal_zero [DecidableEq n] (hsize : 1 < Fintype.card n)
    (S : Submodule ℝ (ActualSU n)) (hS : IsSULieIdeal S)
    (ha : ∀ A B : ActualSU n, A ∈ S → B ∈ S → ⁅A,B⁆ = 0) : S = ⊥ := by
  apply eq_bot_iff.mpr
  intro Z hZ
  rw [Submodule.mem_bot]
  apply su_center_zero hsize
  intro A
  have hB : ⁅Z,A⁆ ∈ S := by
    rw [← lie_skew Z A]
    exact S.neg_mem (hS A Z hZ)
  have hz : suTracePairing ⁅Z,A⁆ ⁅Z,A⁆ = 0 := by
    rw [su_trace_pairing_invariant, ha Z ⁅Z,A⁆ hZ hB]
    simp [suTracePairing]
  rw [← lie_skew A Z, su_trace_pairing_definite _ hz, neg_zero]

theorem su_solvable_ideal_zero [DecidableEq n] (hsize : 1 < Fintype.card n)
    (S : Submodule ℝ (ActualSU n)) (hS : IsSULieIdeal S) (hsol : IsSUSolvable S) : S = ⊥ := by
  obtain ⟨k,hk⟩ := hsol
  induction k generalizing S with
  | zero => exact hk
  | succ k ih =>
    have e := ih (suIdealsDerived S) (su_derived_is_ideal hS) hk
    apply su_abelian_ideal_zero hsize S hS
    intro A B hA hB
    have m := su_derived_contains hA hB
    rwa [e, Submodule.mem_bot] at m

/-- The ordinary radical, as the supremum of every solvable native Lie ideal. -/
def suSolvableRadical (n : Type*) [Fintype n] : Submodule ℝ (ActualSU n) :=
  sSup {S | IsSULieIdeal S ∧ IsSUSolvable S}

theorem su_radical_zero [DecidableEq n] (hsize : 1 < Fintype.card n) :
    suSolvableRadical n = ⊥ := by
  apply eq_bot_iff.mpr
  apply sSup_le
  rintro S ⟨hS,hsol⟩
  exact le_of_eq (su_solvable_ideal_zero hsize S hS hsol)

end CannasHarness.Smooth.Ch26SpecialUnitary

#print axioms CannasHarness.Smooth.Ch26SpecialUnitary.su_center_zero
#print axioms CannasHarness.Smooth.Ch26SpecialUnitary.su_solvable_ideal_zero
#print axioms CannasHarness.Smooth.Ch26SpecialUnitary.su_radical_zero
