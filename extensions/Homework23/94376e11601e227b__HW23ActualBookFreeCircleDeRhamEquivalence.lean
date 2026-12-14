import CannasHarness.HW23ActualComplexOrdinaryCohomologyEquivalence
import CannasHarness.Chapter13SmoothMetricExhaustion

/-! The book's second-countable manifold convention provides the smooth
metric on the same upstairs manifold, via the exactly recovered metric
existence theorem. The original quotient and Cartan data are unchanged. -/

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth Smooth.Ch13SmoothMetricExhaustion

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SecondCountableTopology M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
open scoped CannasHarness.HW23ComplexScalar ActualComplexOrdinaryInstances

/-- The actual complex de Rham-to-Cartan comparison for a free smooth circle
action on a manifold in the book's standing sense. No metric, principal
chart, connection, or quotient data is supplied. This is not a comparison
with ordinary singular or Borel equivariant cohomology. -/
def hw23ActualBookFreeCircleDeRhamEquiv
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    HW23ActualComplexBaseDeRham act free n ≃ₗ[ℂ]
      actualCartanCohomology (E:=E) M (hw23StockCircle_time_smooth act) n :=
  hw23ActualComplexOrdinaryCohomologyEquiv act
    (Classical.choice (smoothMetric_exists (E:=E) (M:=M))) free n

theorem hw23ActualBookFreeCircleDeRhamEquiv_class
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (z : hw23ActualComplexBaseCycles act free n) :
    hw23ActualBookFreeCircleDeRhamEquiv act free n
      (hw23ActualComplexBaseClass act free n z) =
      actualCartanClass (E:=E) M (hw23StockCircle_time_smooth act) n
        (hw23ActualComplexOrdinaryCycleIncl act free n z) :=
  hw23ActualComplexOrdinaryCohomologyEquiv_class act
    (Classical.choice (smoothMetric_exists (E:=E) (M:=M))) free n z

theorem hw23ActualBookFreeCircleDeRhamEquiv_agrees_with_metric
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) :
    hw23ActualBookFreeCircleDeRhamEquiv act free n =
      hw23ActualComplexOrdinaryCohomologyEquiv act G free n :=
  hw23ActualComplexOrdinaryCohomologyEquiv_metric_independent act
    (Classical.choice (smoothMetric_exists (E:=E) (M:=M))) G free n

#print axioms hw23ActualBookFreeCircleDeRhamEquiv_class
#print axioms hw23ActualBookFreeCircleDeRhamEquiv_agrees_with_metric
end CannasHarness.HW23
