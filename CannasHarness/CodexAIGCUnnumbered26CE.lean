import CannasHarness.CodexAIGCCohomology
import Mathlib.Data.Finset.Sort

/-!
# Chapter 26.2 (printed p. 165): Chevalley cochains and their differential

The project's older left-invariant de Rham model and comparison are reused.
Here the cochains instead sit at the identity and the signed two-deletion
formula is explicit.  Existence of a linear differential satisfying this
formula and its square-zero identity is named separately, not assumed as
an axiom. Cohomology is constructed from an operator with those properties.
-/

set_option autoImplicit false
noncomputable section

open scoped ContDiff Manifold BigOperators
open Set

namespace CannasHarness.Smooth

variable {D G : Type*}
  [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D]
  [Group G] [TopologicalSpace G] [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G]

/-- Continuous alternating covectors on the tangent model at the unit.
For finite-dimensional real tangent spaces these are the exterior cochains. -/
abbrev Ch26ChevalleyCochain (D : Type*) [NormedAddCommGroup D] [NormedSpace ℝ D]
    (n : ℕ) := D [⋀^Fin n]→L[ℝ] ℝ

private def ch26CETwoDeleted {n : ℕ} (i j : Fin (n + 2)) : Finset (Fin (n + 2)) :=
  (Finset.univ.erase i).erase j

private theorem ch26CETwoDeleted_card {n : ℕ} {i j : Fin (n + 2)} (h : i ≠ j) :
    (ch26CETwoDeleted i j).card = n := by
  unfold ch26CETwoDeleted
  rw [Finset.card_erase_of_mem (by simp [Ne.symm h]),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
  omega

/-- In positive source degree, the textbook differential is a sum over i<j.
Its arguments are the bracket first, then the remaining indices in their
original order. No alternating operator is manufactured from evaluation
without a proof that the formula produces alternating cochains. -/
def ch26ChevalleyEvalSucc (n : ℕ) (a : Ch26ChevalleyCochain D (n + 1))
    (X : Fin (n + 2) → D) : ℝ :=
  ∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
    if h : i < j then
      (-1 : ℝ) ^ (i.val + j.val) *
        a (Fin.cons (lieBracketAtUnit (G := G) (X i) (X j))
          (fun k ↦ X ((ch26CETwoDeleted i j).orderEmbOfFin (ch26CETwoDeleted_card (ne_of_lt h)) k)))
    else 0

/-- A realization of the genuine textbook operator in alternating covectors.
Both the signed evaluation identity and the square-zero condition are
required fields; neither is treated as an already proved geometric fact. -/
structure Ch26ChevalleyDifferential (G : Type*) [Group G] [TopologicalSpace G]
    [ChartedSpace D G] [LieGroup 𝓘(ℝ, D) ∞ G] where
  d : ∀ n : ℕ, Ch26ChevalleyCochain D n →ₗ[ℝ] Ch26ChevalleyCochain D (n + 1)
  d_zero : d 0 = 0
  formula_succ : ∀ (n : ℕ) (a : Ch26ChevalleyCochain D (n + 1)) (X : Fin (n + 2) → D),
    d (n + 1) a X = ch26ChevalleyEvalSucc (G := G) n a X
  square_zero : ∀ n : ℕ, (d (n + 1)).comp (d n) = 0

/-- Statement that the explicit formula does realize a differential
(including the square-zero exercise). This module does not prove existence. -/
def ch26ChevalleyExistenceStatement : Prop :=
  Nonempty (Ch26ChevalleyDifferential (D := D) G)

/-- The degree-zero boundary is zero. In positive degree it is the image of
the preceding differential. -/
def Ch26ChevalleyDifferential.boundary (δ : Ch26ChevalleyDifferential (D := D) G) :
    (n : ℕ) → Submodule ℝ (Ch26ChevalleyCochain D n)
  | 0 => ⊥
  | n + 1 => LinearMap.range (δ.d n)

theorem Ch26ChevalleyDifferential.boundary_le_cycle
    (δ : Ch26ChevalleyDifferential (D := D) G) (n : ℕ) :
    δ.boundary n ≤ LinearMap.ker (δ.d n) := by
  cases n with
  | zero => exact bot_le
  | succ n => exact (LinearMap.range_le_ker_iff).2 (δ.square_zero n)

/-- Chevalley cohomology is the quotient of closed cochains by boundaries;
the preceding theorem verifies that these boundaries are indeed closed. -/
abbrev Ch26ChevalleyCohomology (δ : Ch26ChevalleyDifferential (D := D) G) (n : ℕ) :=
  cohomologyQuotient (LinearMap.ker (δ.d n)) (δ.boundary n)

/-- Evaluation at the unit of the already defined left-invariant-form model. -/
def ch26ChevalleyEvalAtUnit (n : ℕ) (α : Form D G n) : Ch26ChevalleyCochain D n := α 1

/-- The actual diagram needed to compare the explicit Chevalley operator with
the existing invariant de Rham complex. This is a comparison statement. -/
def ch26ChevalleyExteriorDerivativeComparison
    (δ : Ch26ChevalleyDifferential (D := D) G) : Prop :=
  ∀ (n : ℕ) (α : Form D G n), Form.IsSmooth α → Form.LeftInvariant α →
    δ.d n (ch26ChevalleyEvalAtUnit n α) =
      ch26ChevalleyEvalAtUnit (n + 1) (Form.exteriorDerivative α)

end CannasHarness.Smooth
