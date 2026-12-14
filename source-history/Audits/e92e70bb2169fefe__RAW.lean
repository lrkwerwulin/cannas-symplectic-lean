import CannasHarness.Chapter24WeightedSupportCircle
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-! Literal arbitrary finite-dimensional weights, and an actual
three-dimensional support with nontrivial gcd different from both
of its active weights. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators

namespace CannasHarness.Chapter24WeightedSupportCircleRAW
open Chapter24WeightedSupportCircle

theorem literal_arbitrary_weighted_radian_stabilizer
    (n : ℕ) (w : Fin n → ℕ) (z : Fin n → ℂ)
    (g : Multiplicative (AddCircle (2 * Real.pi))) :
    letI := weightedAction w
    g • z = z ↔
      ((activeCoordinates z).gcd w) • Multiplicative.toAdd g = 0 := by
  exact actual_stabilizer_active_weight_gcd w g z

private def exampleWeights : Fin 3 → ℕ := ![6,10,15]
private def examplePoint : Fin 3 → ℂ := ![1,1,0]

theorem literal_three_dimensional_weights_stabilizer_two :
    letI := weightedAction exampleWeights
    Nonempty (Fin 2 ≃ {g : Multiplicative (AddCircle (2 * Real.pi)) // g • examplePoint = examplePoint}) := by
  letI := weightedAction exampleWeights
  have hp : ∀ i : Fin 3, 0 < exampleWeights i := by
    intro i
    fin_cases i <;> norm_num [exampleWeights]
  have hz : momentValue exampleWeights examplePoint < 0 := by
    have h₂ : examplePoint (2 : Fin 3) = 0 := rfl
    rw [momentValue,Fin.sum_univ_three,h₂]
    norm_num [exampleWeights,examplePoint]
  have hs : activeCoordinates examplePoint = ({0,1} : Finset (Fin 3)) := by
    classical
    ext i
    fin_cases i <;> simp [activeCoordinates,examplePoint]
  have hg : activeWeightGcd exampleWeights examplePoint = 2 := by
    rw [activeWeightGcd,hs,Finset.gcd_insert,Finset.gcd_singleton]
    decide
  have he := actual_stabilizer_equiv_finite_gcd exampleWeights hp examplePoint hz
  rw [hg] at he
  exact he

#print axioms literal_arbitrary_weighted_radian_stabilizer
#print axioms literal_three_dimensional_weights_stabilizer_two
end CannasHarness.Chapter24WeightedSupportCircleRAW
