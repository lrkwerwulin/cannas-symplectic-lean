import CannasHarness.HW23ActualBookFreeCircleDeRhamEquivalence

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M] [SecondCountableTopology M]
local notation "IC" => 𝓘(ℝ,EuclideanSpace ℝ (Fin 1))
local notation "IM" => 𝓘(ℝ,E)
open scoped CannasHarness.HW23ComplexScalar ActualComplexOrdinaryInstances

theorem raw_metric_not_a_supplied_argument
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    Nonempty (HW23ActualComplexBaseDeRham act free n ≃ₗ[ℂ]
      actualCartanCohomology (E:=E) M (hw23StockCircle_time_smooth act) n) :=
  ⟨hw23ActualBookFreeCircleDeRhamEquiv act free n⟩

theorem raw_metric_free_book_pullback_tensor_one
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (a : hw23ActualBaseHomogeneous act free n)
    (ha : hw23ActualComplexBaseD act free n ((1:ℂ) ⊗ₜ[ℝ] a) = 0) :
    ∃ v : actualCartanCycles (E:=E) M (hw23StockCircle_time_smooth act) n,
      hw23ActualBookFreeCircleDeRhamEquiv act free n
        (hw23ActualComplexBaseClass act free n ⟨(1:ℂ) ⊗ₜ[ℝ] a,LinearMap.mem_ker.mpr ha⟩) =
          actualCartanClass (E:=E) M (hw23StockCircle_time_smooth act) n v ∧
      v.val.val = (hw23ActualBasePure_pull act free a).val ⊗ₜ[ℝ] (1:Polynomial ℂ) := by
  let z : hw23ActualComplexBaseCycles act free n :=
    ⟨(1:ℂ) ⊗ₜ[ℝ] a,LinearMap.mem_ker.mpr ha⟩
  refine ⟨hw23ActualComplexOrdinaryCycleIncl act free n z,
    hw23ActualBookFreeCircleDeRhamEquiv_class act free n z,?_⟩
  change (hw23ActualComplexOrdinaryInclusion act free n ((1:ℂ) ⊗ₜ[ℝ] a)).val =
      (hw23ActualBasePure_pull act free a).val ⊗ₜ[ℝ] (1:Polynomial ℂ)
  rw [hw23ActualComplexOrdinaryInclusion_tmul,map_one]

#print axioms raw_metric_not_a_supplied_argument
#print axioms raw_metric_free_book_pullback_tensor_one
end CannasHarness.HW23
