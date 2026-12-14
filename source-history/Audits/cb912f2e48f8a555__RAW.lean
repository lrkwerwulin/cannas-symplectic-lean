import CannasHarness.HW23ActualHaarOriginalOrdinaryInclPullback
import CannasHarness.HW23ActualHaarDChainHomotopy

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

/-- With the original split arrow, evaluation really is a cochain map
for the ordinary exterior differentiation of the same orbit quotient. -/
theorem raw_actual_Haar_evaluate_original_finite_arrow
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (w : hw23ActualQuotientSplitGrade act free n) :
    (hw23ActualHaarOrdinaryEval act G free (n+1) (hw23ActualFinitePairArrow act G free n w)).val =
      hw23ActualIntegerDerivativeValue act free n (hw23ActualHaarOrdinaryEval act G free n w).val := by
  rw [hw23ActualHaarOrdinaryEval_chain, hw23ActualPairDAtInteger_value]

theorem raw_actual_Haar_division_commutes_with_finite_exterior_d
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (a : hw23ActualQuotientSingleColumn act free n) :
    hw23ActualHaarDivision act G free (hw23ActualColumnExteriorD act free n a).val =
      (hw23ActualColumnExteriorD act free (n-2) (hw23ActualHaarDivisionGraded act G free n a)).val :=
  hw23ActualHaarDivisionColumn_d_commutes_value act G free n a

theorem raw_actual_Haar_full_cochain_homotopy
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (w : hw23ActualQuotientSplitGrade act free n) :
    (hw23ActualFinitePairArrow act G free (n-1) (hw23ActualHaarFiniteHomotopy act G free n w)).val +
        (hw23ActualHaarFiniteHomotopy act G free (n+1) (hw23ActualFinitePairArrow act G free n w)).val =
      w.val - (Finsupp.single 0 (hw23ActualHaarOrdinaryEval act G free n w).val,0) :=
  hw23ActualHaarFiniteHomotopy_identity act G free n w

theorem raw_actual_Haar_book_pullback_tensor_one
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i : ℕ) (a : hw23ActualBaseHomogeneous act free i) :
    ((hw23ActualHaarTotalToFiniteColumns act G free i).symm
       (hw23ActualHaarOrdinaryIncl act free i
          (hw23ActualQuotientPairGrade_ofNatEquiv act free i (a,0)))).val =
      (hw23ActualBasePure_pull act free a).val ⊗ₜ[ℝ] (1 : Polynomial ℂ) := by
  rw [hw23ActualHaarOrdinaryIncl_original_pullback]
  have h : (hw23ActualBasePure_pull act free (0 : hw23ActualBaseHomogeneous act free i)).val = 0 :=
    congrArg Subtype.val ((hw23ActualBasePullLinear act free i).map_zero)
  rw [h,TensorProduct.zero_tmul,add_zero]

#print axioms raw_actual_Haar_evaluate_original_finite_arrow
#print axioms raw_actual_Haar_division_commutes_with_finite_exterior_d
#print axioms raw_actual_Haar_full_cochain_homotopy
#print axioms raw_actual_Haar_book_pullback_tensor_one
end CannasHarness.HW23
