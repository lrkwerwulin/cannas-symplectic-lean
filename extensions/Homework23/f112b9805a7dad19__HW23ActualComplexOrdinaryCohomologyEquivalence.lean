import CannasHarness.HW23ActualComplexCartanCycleResidual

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

theorem hw23ActualComplexOrdinaryClassIncl_injective
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    Function.Injective (hw23ActualComplexOrdinaryClassIncl act free n) := by
  intro a b he
  obtain ⟨a0,rfl⟩ := (Submodule.mkQ_surjective (hw23ActualComplexBaseBoundaries act free n)) a
  obtain ⟨b0,rfl⟩ := (Submodule.mkQ_surjective (hw23ActualComplexBaseBoundaries act free n)) b
  change hw23ActualComplexOrdinaryClassIncl act free n (hw23ActualComplexBaseClass act free n a0) =
    hw23ActualComplexOrdinaryClassIncl act free n (hw23ActualComplexBaseClass act free n b0) at he
  rw [hw23ActualComplexOrdinaryClassIncl_apply,hw23ActualComplexOrdinaryClassIncl_apply] at he
  cases n with
  | zero =>
    let h := hw23StockCircle_time_smooth act
    let ia := hw23ActualComplexOrdinaryCycleIncl act free 0 a0
    let ib := hw23ActualComplexOrdinaryCycleIncl act free 0 b0
    change (Submodule.Quotient.mk ia : actualCartanCohomology (E:=E) M h 0) =
      Submodule.Quotient.mk ib at he
    rw [Submodule.Quotient.eq] at he
    have hmem : ia-ib ∈ actualCartanBoundaries (E:=E) M h 0 := he
    have hz : ia-ib = 0 := (Submodule.mem_bot ℂ).mp hmem
    have hval : ia.val = ib.val := congrArg Subtype.val (sub_eq_zero.mp hz)
    have hev := congrArg (hw23ActualComplexOrdinaryEvaluation act G free 0) hval
    change hw23ActualComplexOrdinaryEvaluation act G free 0
        (hw23ActualComplexOrdinaryInclusion act free 0 a0.val) =
      hw23ActualComplexOrdinaryEvaluation act G free 0
        (hw23ActualComplexOrdinaryInclusion act free 0 b0.val) at hev
    rw [hw23ActualComplexOrdinaryEvaluation_inclusion,hw23ActualComplexOrdinaryEvaluation_inclusion] at hev
    exact congrArg (hw23ActualComplexBaseClass act free 0) (Subtype.ext hev)
  | succ n =>
    let h := hw23StockCircle_time_smooth act
    let i0 := hw23ActualComplexOrdinaryInclusion act free (n+1)
    let E0 := hw23ActualComplexOrdinaryEvaluation act G free n
    let E1 := hw23ActualComplexOrdinaryEvaluation act G free (n+1)
    let d := hw23ActualComplexBaseD act free n
    obtain ⟨v,hv⟩ := (actualCartanClass_eq_iff_actual_boundary (E:=E) M h n _ _).mp he
    have hv' : i0 a0.val-i0 b0.val = actualCartanDegreeD (E:=E) M h n v :=
      Subtype.ext hv
    have hev := congrArg E1 hv'
    rw [E1.map_sub,hw23ActualComplexOrdinaryEvaluation_inclusion,
      hw23ActualComplexOrdinaryEvaluation_inclusion,hw23ActualComplexOrdinaryEvaluation_chain] at hev
    change (Submodule.Quotient.mk a0 : HW23ActualComplexBaseDeRham act free (n+1)) =
      Submodule.Quotient.mk b0
    rw [Submodule.Quotient.eq]
    change a0-b0 ∈ LinearMap.range (hw23ActualComplexBaseBoundaryIntoCycles act free n)
    exact ⟨E0 v,Subtype.ext hev.symm⟩

theorem hw23ActualComplexOrdinaryClassIncl_surjective
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    Function.Surjective (hw23ActualComplexOrdinaryClassIncl act free n) := by
  intro y
  let h := hw23StockCircle_time_smooth act
  obtain ⟨z,rfl⟩ := actualCartanClass_surjective (E:=E) M h n y
  let t := hw23ActualComplexOrdinaryEvaluation act G free n z.val
  have hz : actualCartanDegreeD (E:=E) M h n z.val = 0 := LinearMap.mem_ker.mp z.property
  have ht : hw23ActualComplexBaseD act free n t = 0 :=
    (hw23ActualComplexOrdinaryEvaluation_chain act G free n z.val).symm.trans
      ((congrArg (hw23ActualComplexOrdinaryEvaluation act G free (n+1)) hz).trans
        ((hw23ActualComplexOrdinaryEvaluation act G free (n+1)).map_zero))
  let z0 : hw23ActualComplexBaseCycles act free n := ⟨t,LinearMap.mem_ker.mpr ht⟩
  refine ⟨hw23ActualComplexBaseClass act free n z0,?_⟩
  rw [hw23ActualComplexOrdinaryClassIncl_apply]
  cases n with
  | zero =>
    exact congrArg (actualCartanClass (E:=E) M h 0)
      (Subtype.ext (hw23ActualComplexOrdinaryEvaluation_cycles_grade_zero act G free z))
  | succ n =>
    symm
    apply (actualCartanClass_eq_iff_actual_boundary (E:=E) M h n z _).2
    exact hw23ActualComplexOrdinaryEvaluation_cycles_boundary act G free n z

/-- Genuine complex de Rham cohomology of the actual smooth orbit quotient
versus the existing actual Cartan cohomology. The function is exactly
the class map induced by π* tensor the constants, for any supplied smooth
metric. This is not a comparison with an unconstructed singular-cohomology model. -/
def hw23ActualComplexOrdinaryCohomologyEquiv
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    HW23ActualComplexBaseDeRham act free n ≃ₗ[ℂ]
      actualCartanCohomology (E:=E) M (hw23StockCircle_time_smooth act) n :=
  LinearEquiv.ofBijective (hw23ActualComplexOrdinaryClassIncl act free n)
    ⟨hw23ActualComplexOrdinaryClassIncl_injective act G free n,
      hw23ActualComplexOrdinaryClassIncl_surjective act G free n⟩

theorem hw23ActualComplexOrdinaryCohomologyEquiv_class
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (z : hw23ActualComplexBaseCycles act free n) :
    hw23ActualComplexOrdinaryCohomologyEquiv act G free n
      (hw23ActualComplexBaseClass act free n z) =
      actualCartanClass (E:=E) M (hw23StockCircle_time_smooth act) n
        (hw23ActualComplexOrdinaryCycleIncl act free n z) :=
  hw23ActualComplexOrdinaryClassIncl_apply act free n z

theorem hw23ActualComplexOrdinaryCohomologyEquiv_metric_independent
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G G' : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    hw23ActualComplexOrdinaryCohomologyEquiv act G free n =
      hw23ActualComplexOrdinaryCohomologyEquiv act G' free n := by
  apply LinearEquiv.ext
  intro z
  rfl

#print axioms hw23ActualComplexOrdinaryClassIncl_injective
#print axioms hw23ActualComplexOrdinaryClassIncl_surjective
#print axioms hw23ActualComplexOrdinaryCohomologyEquiv_class
#print axioms hw23ActualComplexOrdinaryCohomologyEquiv_metric_independent
end CannasHarness.HW23
