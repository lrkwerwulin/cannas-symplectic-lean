import CannasHarness.CodexAIGCHodge
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Intervals

/-!
# Cannas da Silva, Lecture 17, §17.2 (printed pp. 100–101)
The real/complex comparison and analytic nonvanishing items are statement
predicates, not proofs of the geometric inputs. Numerical consequences below
are proved from their explicit arithmetic hypotheses.
-/

set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold BigOperators
open Set

namespace CannasHarness.Smooth

section Cohomology

variable {n : ℕ} {X : Type*}
  [TopologicalSpace X] [ChartedSpace (RealCoordinates n) X]
  [IsManifold 𝓘(ℝ, RealCoordinates n) ∞ X]

/-- The Betti number in §17.2: real de Rham dimension. -/
def deRhamBettiNumber (k : ℕ) : ℕ :=
  Module.finrank ℝ (DeRhamCohomology (RealCoordinates n) X univ k)

/-- The Hodge number in §17.2: complex Dolbeault dimension. -/
def dolbeaultHodgeNumber (J : AlmostComplexStructure (RealCoordinates n) X)
    (r s : ℕ) : ℕ :=
  Module.finrank ℂ (DolbeaultCohomology J r s)

/-- The dimension identity and Hodge symmetry in §17.2. The real de Rham
dimension is used as in the text; the existing Hodge decomposition instead
starts with complex de Rham cohomology. -/
def kahlerBettiHodgeRelationsStatement [CompactSpace X]
    (J : AlmostComplexStructure (RealCoordinates n) X)
    (w : SymplecticForm (RealCoordinates n) X) : Prop :=
  IsKahler J w →
    (∀ k : ℕ, deRhamBettiNumber (n := n) (X := X) k =
      ∑ r ∈ Finset.range (k + 1), dolbeaultHodgeNumber J r (k - r)) ∧
    (∀ r s : ℕ, dolbeaultHodgeNumber J r s = dolbeaultHodgeNumber J s r)

/-- §17.2(1), odd Betti numbers of a compact Kähler manifold are even. -/
def compactKahlerOddBettiStatement [CompactSpace X]
    (J : AlmostComplexStructure (RealCoordinates n) X)
    (w : SymplecticForm (RealCoordinates n) X) : Prop :=
  IsKahler J w → ∀ k : ℕ, Even (deRhamBettiNumber (n := n) (X := X) (2 * k + 1))

private theorem oddDiagonalSum_even (h : ℕ → ℕ → ℕ) (k : ℕ)
    (hs : ∀ r s, h r s = h s r) :
    Even (∑ r ∈ Finset.range (2 * k + 1 + 1), h r (2 * k + 1 - r)) := by
  let F := fun r : ℕ => h r (2 * k + 1 - r)
  refine ⟨∑ r ∈ Finset.range (k + 1), F r, ?_⟩
  change ∑ r ∈ Finset.range (2 * k + 1 + 1), F r = _
  have hsplit : 2 * k + 1 + 1 = k + 1 + (k + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  congr 1
  rw [← Finset.sum_range_reflect (fun r => F ((k + 1) + r)) (k + 1)]
  apply Finset.sum_congr rfl
  intro r hr
  simp only [Finset.mem_range] at hr
  simp only [F]
  rw [hs]
  congr 1 <;> omega

/-- Odd parity follows by pairing the two reflected halves of the odd
diagonal, assuming the actual Betti/Hodge dimension relations. -/
theorem compactKahlerOddBetti_of_relations [CompactSpace X]
    (J : AlmostComplexStructure (RealCoordinates n) X)
    (w : SymplecticForm (RealCoordinates n) X)
    (h : kahlerBettiHodgeRelationsStatement J w) :
    compactKahlerOddBettiStatement J w := by
  intro hK k
  change Even (deRhamBettiNumber (n := n) (X := X) (2 * k + 1))
  rw [(h hK).1 (2 * k + 1)]
  exact oddDiagonalSum_even (dolbeaultHodgeNumber J) k (h hK).2

/-- §17.2(2), the first off-diagonal Hodge number is half the first Betti
number. The doubled equality avoids truncating division in ℕ. -/
def compactKahlerFirstHodgeStatement [CompactSpace X]
    (J : AlmostComplexStructure (RealCoordinates n) X)
    (w : SymplecticForm (RealCoordinates n) X) : Prop :=
  IsKahler J w →
    deRhamBettiNumber (n := n) (X := X) 1 = 2 * dolbeaultHodgeNumber J 1 0

theorem compactKahlerFirstHodge_of_relations [CompactSpace X]
    (J : AlmostComplexStructure (RealCoordinates n) X)
    (w : SymplecticForm (RealCoordinates n) X)
    (h : kahlerBettiHodgeRelationsStatement J w) :
    compactKahlerFirstHodgeStatement J w := by
  intro hK
  have hsum := (h hK).1 1
  have hsym := (h hK).2 0 1
  change deRhamBettiNumber (n := n) (X := X) 1 = 2 * dolbeaultHodgeNumber J 1 0
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    show 1 - 0 = 1 by decide, show 1 - 1 = 0 by decide] at hsum
  rw [hsym] at hsum
  omega

/-- §17.2(4), positivity of the diagonal Hodge numbers in the geometric range.
A complex manifold of complex dimension d is described here in 2d real coordinates. -/
def compactKahlerPositiveDiagonalHodgeStatement
    {d : ℕ} {Y : Type*} [TopologicalSpace Y] [Nonempty Y] [CompactSpace Y]
    [ChartedSpace (RealCoordinates (2 * d)) Y]
    [IsManifold 𝓘(ℝ, RealCoordinates (2 * d)) ∞ Y]
    (J : AlmostComplexStructure (RealCoordinates (2 * d)) Y)
    (w : SymplecticForm (RealCoordinates (2 * d)) Y) : Prop :=
  IsKahler J w → ∀ k ≤ d, 0 < dolbeaultHodgeNumber J k k

end Cohomology

section Powers

variable {d : ℕ} {Y : Type*}
  [TopologicalSpace Y] [ChartedSpace (RealCoordinates (2 * d)) Y]
  [IsManifold 𝓘(ℝ, RealCoordinates (2 * d)) ∞ Y]

/-- Evaluation of the actual unscaled wedge power of the given 2-form.
The full alternation counts internal permutations of each pair twice.
No division by k! is taken: this is ω^k, not the volume-normalized ω^k/k!. -/
def symplecticWedgePowerEval (w : SymplecticForm (RealCoordinates (2 * d)) Y)
    (k : ℕ) (p : Y) (v : Fin (2 * k) → RealCoordinates (2 * d)) : ℝ :=
  (1 / (2 : ℝ)^k) * ∑ σ : Equiv.Perm (Fin (2 * k)),
    ((↑(Equiv.Perm.sign σ) : ℤ) : ℝ) *
      ∏ i : Fin k, Form.eval₂ w.form p
        (v (σ ⟨2 * i.val, by omega⟩)) (v (σ ⟨2 * i.val + 1, by omega⟩))

/-- §17.2(3), the actual powers of ω are closed and their real classes
are nonzero. The equality on evaluations fixes the representative and
does not allow choosing an unrelated nonzero class. -/
def compactSymplecticPowersNonzeroStatement [Nonempty Y] [CompactSpace Y]
    (w : SymplecticForm (RealCoordinates (2 * d)) Y) : Prop :=
  ∀ k ≤ d, ∃ α : deRhamCocycles (RealCoordinates (2 * d)) Y univ (2 * k),
    (∀ p v, α.1 p v = symplecticWedgePowerEval w k p v) ∧ deRhamClass α ≠ 0

end Powers

#print axioms compactKahlerOddBetti_of_relations
#print axioms compactKahlerFirstHodge_of_relations

end CannasHarness.Smooth
