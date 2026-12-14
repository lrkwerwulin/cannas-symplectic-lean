import CannasHarness.Chapter29ActualFacetActiveIntegerReadouts
import CannasHarness.Chapter29ActualFacetPhaseQuotientTransport

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
noncomputable section

open Set Function
open scoped BigOperators
namespace CannasHarness.Chapter29ActualFacetKernelIntegralCharacters
open CannasHarness.Chapter29ActualPrimitiveFacetPresentation
open CannasHarness.Chapter29ActualFacetPhaseQuotientTransport
open CannasHarness.Chapter29ActualFacetRegularFromActiveSupport
open CannasHarness.Chapter29ActualFacetActiveIntegerReadouts

variable {K I : Type} [Fintype K] {P : Set ((K → ℝ) →L[ℝ] ℝ)}
  (A : ActualPrimitiveFacetPresentation K I P)
local notation "V" => ((K → ℝ) →L[ℝ] ℝ)

private theorem facetCharacter_zpow_sum {J : Type} (s : Finset J) (m : J → ℤ) (z : Circle) :
    z ^ (∑ j ∈ s, m j) = ∏ j ∈ s, z ^ m j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi,Finset.prod_insert hi,zpow_add,ih]

/-- Exact integer character readout of the actual monomial phase map.
The exponents are signed integers, including possible negative entries. -/
theorem facetPhaseNormal_integer_character (g : ↥A.indices → Circle) (d : K → ℤ) :
    (∏ i, g i ^ facetIntegerRowEval d (A.rows i.val)) =
      ∏ k, (facetPhaseNormal A g k) ^ d k := by
  classical
  calc
    (∏ i, g i ^ facetIntegerRowEval d (A.rows i.val)) =
        ∏ i : ↥A.indices, ∏ k : K, (g i ^ (A.rows i.val k)) ^ d k := by
      apply Finset.prod_congr rfl
      intro i _
      rw [facetIntegerRowEval,facetCharacter_zpow_sum]
      apply Finset.prod_congr rfl
      intro k _
      rw [mul_comm,zpow_mul]
    _ = ∏ k : K, ∏ i : ↥A.indices, (g i ^ (A.rows i.val k)) ^ d k :=
      Finset.prod_comm
    _ = ∏ k : K, (facetPhaseNormal A g k) ^ d k := by
      apply Finset.prod_congr rfl
      intro k _
      exact Finset.prod_zpow (fun i : ↥A.indices ↦ g i ^ A.rows i.val k) Finset.univ (d k)

theorem facetPhaseKernel_all_integer_characters (g : (facetPhaseNormal A).ker) (d : K → ℤ) :
    (∏ i, g.val i ^ facetIntegerRowEval d (A.rows i.val)) = 1 := by
  rw [facetPhaseNormal_integer_character A,show facetPhaseNormal A g.val = 1 from g.property]
  simp

/-- The actual coordinate subgroup supported on the complete active
family intersects the actual monomial kernel trivially, provided
its simultaneous integral dual readouts are available. -/
theorem facetPhaseKernel_active_supported_eq_one (q : V)
    (hQ : FacetActiveIntegerReadoutsAt A q) (g : (facetPhaseNormal A).ker)
    (hOff : ∀ i : ↥A.indices, q (realRow (A.rows i.val)) ≠ A.bounds i.val → g.val i = 1) :
    g = 1 := by
  classical
  apply Subtype.ext
  funext i
  change g.val i = 1
  by_cases hi : q (realRow (A.rows i.val)) = A.bounds i.val
  · let a : facetPhysicalActive A q := ⟨i,hi⟩
    obtain ⟨d,h1,h0⟩ := hQ a
    have hp : (∏ j, g.val j ^ facetIntegerRowEval d (A.rows j.val)) = g.val i := by
      rw [Finset.prod_eq_single i]
      · rw [show facetIntegerRowEval d (A.rows i.val) = 1 from h1,zpow_one]
      · intro j _ hji
        by_cases hj : q (realRow (A.rows j.val)) = A.bounds j.val
        · let b : facetPhysicalActive A q := ⟨j,hj⟩
          have hb : b ≠ a := fun h ↦ hji (congrArg Subtype.val h)
          rw [show facetIntegerRowEval d (A.rows j.val) = 0 from h0 b hb,zpow_zero]
        · rw [hOff j hj,one_zpow]
      · intro h
        exact False.elim (h (Finset.mem_univ i))
    exact hp.symm.trans (facetPhaseKernel_all_integer_characters A g d)
  · exact hOff i hi

#print axioms facetPhaseNormal_integer_character
#print axioms facetPhaseKernel_all_integer_characters
#print axioms facetPhaseKernel_active_supported_eq_one
end CannasHarness.Chapter29ActualFacetKernelIntegralCharacters
