import CannasHarness.HW23ActualComplexOrdinaryCohomologyEquivalence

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

theorem raw_complex_ordinary_cycle_induced_class
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (v : hw23ActualComplexBaseCycles act free n) :
    hw23ActualComplexOrdinaryCohomologyEquiv act G free n
      (hw23ActualComplexBaseClass act free n v) =
      actualCartanClass (E:=E) M (hw23StockCircle_time_smooth act) n
        (hw23ActualComplexOrdinaryCycleIncl act free n v) :=
  hw23ActualComplexOrdinaryCohomologyEquiv_class act G free n v

theorem raw_complex_ordinary_quotient_scalar
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (z : ℂ) (v : HW23ActualComplexBaseDeRham act free n) :
    hw23ActualComplexOrdinaryCohomologyEquiv act G free n (z • v) =
      z • hw23ActualComplexOrdinaryCohomologyEquiv act G free n v :=
  (hw23ActualComplexOrdinaryCohomologyEquiv act G free n).map_smul z v

theorem raw_complex_book_pullback_tensor_one
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (a : hw23ActualBaseHomogeneous act free n) :
    (hw23ActualComplexOrdinaryInclusion act free n ((1:ℂ) ⊗ₜ[ℝ] a)).val =
      (hw23ActualBasePure_pull act free a).val ⊗ₜ[ℝ] (1:Polynomial ℂ) := by
  rw [hw23ActualComplexOrdinaryInclusion_tmul,map_one]

theorem raw_complex_ordinary_canonical_inclusion
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G G' : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) :
    hw23ActualComplexOrdinaryCohomologyEquiv act G free n =
      hw23ActualComplexOrdinaryCohomologyEquiv act G' free n :=
  hw23ActualComplexOrdinaryCohomologyEquiv_metric_independent act G G' free n

#print axioms raw_complex_ordinary_cycle_induced_class
#print axioms raw_complex_ordinary_quotient_scalar
#print axioms raw_complex_book_pullback_tensor_one
#print axioms raw_complex_ordinary_canonical_inclusion
end CannasHarness.HW23
