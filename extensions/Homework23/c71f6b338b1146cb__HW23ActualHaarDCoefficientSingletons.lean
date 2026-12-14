import CannasHarness.HW23ActualHaarIntegerDerivativeValue
import CannasHarness.HW23ActualHaarFiniteDivision

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "IB" => 𝓘(ℝ,B)
local notation "Forms" => invariantForms IM M

local notation "RForms" => (Q → EA (Module.Dual ℝ B))
local notation "V" => (RForms × RForms)
local notation "Poly" => (ℕ →₀ V)

/-- Genuine spanning columns, each coefficient belonging to its literal integer grade. -/
def hw23ActualQuotientTypedSingle
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (j : ℕ) (u : hw23ActualQuotientPairGrade act free (n-2*(j:ℤ))) :
    hw23ActualQuotientSingleColumn act free n := ⟨Finsupp.single j u.val,by
      intro k
      by_cases h : k = j
      · subst k
        rw [Finsupp.single_eq_same]
        exact u.property
      · rw [Finsupp.single_eq_of_ne h]
        exact Submodule.zero_mem _⟩

theorem hw23ActualQuotientTypedSingle_sum
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (a : hw23ActualQuotientSingleColumn act free n) :
    (∑ j ∈ a.val.support, hw23ActualQuotientTypedSingle act free n j ⟨a.val j,a.property j⟩) = a := by
  apply Subtype.ext
  change ((hw23ActualQuotientSingleColumn act free n).subtype
    (∑ j ∈ a.val.support, hw23ActualQuotientTypedSingle act free n j ⟨a.val j,a.property j⟩)) = a.val
  rw [map_sum]
  exact Finsupp.sum_single a.val

theorem hw23ActualQuotientTypedSingle_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (j : ℕ) (a : hw23ActualQuotientPairGrade act free (n-2*(j:ℤ))) :
    (hw23ActualQuotientTypedSingle act free n j a).val = Finsupp.single j a.val := rfl

theorem hw23ActualQuotientColumnD_single_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (j : ℕ) (a : hw23ActualQuotientPairGrade act free (n-2*(j:ℤ))) :
    (hw23ActualColumnExteriorD act free n (hw23ActualQuotientTypedSingle act free n j a)).val =
      Finsupp.single j (hw23ActualIntegerDerivativeValue act free (n-2*(j:ℤ)) a.val) := by
  apply Finsupp.ext
  intro k
  rw [hw23ActualColumnExteriorD_value,hw23ActualPairDAtInteger_value]
  by_cases h : k = j
  · subst k
    change hw23ActualIntegerDerivativeValue act free _ ((Finsupp.single j a.val) j) = _
    rw [Finsupp.single_eq_same,Finsupp.single_eq_same]
  · change hw23ActualIntegerDerivativeValue act free _ ((Finsupp.single j a.val) k) = _
    rw [Finsupp.single_eq_of_ne h,Finsupp.single_eq_of_ne h]
    exact (hw23ActualPairDAtInteger_value act free _ 0).symm.trans
      (congrArg Subtype.val ((hw23ActualPairDAtInteger act free _).map_zero))

#print axioms hw23ActualQuotientTypedSingle_sum
#print axioms hw23ActualQuotientTypedSingle_value
#print axioms hw23ActualQuotientColumnD_single_value
end CannasHarness.HW23
