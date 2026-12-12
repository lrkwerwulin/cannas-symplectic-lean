import CannasHarness.CodexAIGCVolume
import CannasHarness.CodexAIGCCohomology
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.Algebra.BigOperators.Intervals
set_option warningAsError true
set_option autoImplicit false

noncomputable section

open scoped ContDiff Manifold BigOperators
open Set

namespace CannasHarness.Smooth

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

end CannasHarness.Smooth
