import CannasHarness.HW23ActualHaarFiniteDivisionIdentities
import CannasHarness.HW23ActualHaarDivisionComplexScalars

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

/-- Literal positive curvature power convention, not evaluation at -β. -/
theorem raw_actual_Haar_horizontal_evaluation
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (w : hw23ActualQuotientSplitGrade act free n) :
    let β := (hw23ActualHaarBaseCurvature act G free).val
    (hw23ActualHaarOrdinaryEval act G free n w).val =
      w.val.1.sum (fun j u => (β^j*u.1,β^j*u.2)) :=
  hw23ActualHaarEvalColumn_actual_wedge_powers act G free n ⟨w.val.1,w.property.1⟩

theorem raw_actual_Haar_eval_of_ordinary
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (u : hw23ActualQuotientPairGrade act free n) :
    hw23ActualHaarOrdinaryEval act G free n (hw23ActualHaarOrdinaryIncl act free n u) = u :=
  hw23ActualHaarOrdinaryEvalIncl act G free n u

/-- In the same two-column model H has degree −1 and correct sign. It
does not designate a homotopy identity for the full arrow yet. -/
theorem raw_actual_Haar_negative_division_vertical
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (w : hw23ActualQuotientSplitGrade act free n) :
    (hw23ActualHaarFiniteHomotopy act G free n w).val =
      (0,-Finsupp.lsum ℝ (hw23ActualHaarDivisionOnMonomial act G free) w.val.1) :=
  hw23ActualHaarFiniteHomotopy_values act G free n w

/-- The true successor shift and true curvature of the same
column, not an unspecified operator. -/
theorem raw_actual_Haar_division_left_inverse
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (b : hw23ActualQuotientSingleColumn act free n) :
    hw23ActualHaarDivision act G free ((hw23ActualColumnTimesX act free n b).val -
      (hw23ActualColumnCurvature act G free n b).val) = b.val := by
  rw [←hw23ActualHaarXSubCurvature_column_value act G free n b]
  exact hw23ActualHaarDivision_xSubCurvature act G free b.val

theorem raw_actual_Haar_division_remainder
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (a : hw23ActualQuotientSingleColumn act free n) :
    let qa := hw23ActualHaarDivisionGraded act G free n a
    (hw23ActualColumnTimesX act free (n-2) qa).val -
        (hw23ActualColumnCurvature act G free (n-2) qa).val =
      a.val - Finsupp.single 0 (hw23ActualHaarEvalColumn act G free n a).val := by
  dsimp only
  rw [←hw23ActualHaarXSubCurvature_column_value,hw23ActualHaarDivisionGraded_value]
  exact hw23ActualHaarXSubCurvature_division act G free a.val

#print axioms raw_actual_Haar_horizontal_evaluation
#print axioms raw_actual_Haar_eval_of_ordinary
#print axioms raw_actual_Haar_negative_division_vertical
#print axioms raw_actual_Haar_division_left_inverse
#print axioms raw_actual_Haar_division_remainder
end CannasHarness.HW23
