import CannasHarness.HW23ActualOrdinaryCohomologyClassMap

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

open scoped CannasHarness.HW23ComplexScalar ActualComplexOrdinaryInstances

theorem hw23ActualQuotientSplitGrade_negative_zero
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ)
    (h : n < 0) (w : hw23ActualQuotientSplitGrade act free n) :
    w = 0 := by
  let a : hw23ActualQuotientSingleColumn act free n := ⟨w.val.1,w.property.1⟩
  let b : hw23ActualQuotientSingleColumn act free (n-1) := ⟨w.val.2,w.property.2⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Finsupp.ext
    intro j
    change a.val j = 0
    exact hw23ActualQuotientColumn_vanish act free n a j (by omega)
  · apply Finsupp.ext
    intro j
    change b.val j = 0
    exact hw23ActualQuotientColumn_vanish act free (n-1) b j (by omega)

theorem hw23ActualHaarFiniteHomotopy_grade_zero
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (w : hw23ActualQuotientSplitGrade act free 0) :
    hw23ActualHaarFiniteHomotopy act G free 0 w = 0 :=
  hw23ActualQuotientSplitGrade_negative_zero act free (0-1) (by omega) _

theorem hw23ActualComplexBaseD_coords_int
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (t : HW23ActualComplexBaseCochain act free n) :
    (hw23ActualComplexBaseCochain_coords act free (n+1) (hw23ActualComplexBaseD act free n t)).val =
      (hw23ActualPairDAtInteger act free n (hw23ActualComplexBaseCochain_coords act free n t)).val :=
  (congrArg Subtype.val (hw23ActualComplexBaseD_coords act free n t)).trans
    (hw23ActualPairDAtInteger_nat_value act free n _).symm

#print axioms hw23ActualQuotientSplitGrade_negative_zero
#print axioms hw23ActualHaarFiniteHomotopy_grade_zero
#print axioms hw23ActualComplexBaseD_coords_int
end CannasHarness.HW23
