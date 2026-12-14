import CannasHarness.HW23ActualComplexOrdinaryCoordinates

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

open scoped CannasHarness.HW23ComplexScalar

namespace ActualComplexOrdinaryInstances

/-- The very same canonical subtype instances as the original Cartan
file, made explicit in this exact comparison scope to avoid searching
through the nested quotient ambient type. -/
scoped instance (priority := 2500) cartanDegreeGroup (n : ℕ) :
    AddCommGroup (actualCartanCochainDegree (E:=E) M n) :=
  @Submodule.addCommGroup ℂ (equivariant IM M) _ _ _
    (actualCartanCochainDegree (E:=E) M n)

scoped instance (priority := 2500) cartanCycleGroup
    (h : ContMDiff ((𝓘(ℝ,ℝ)).prod IM) IM ∞ (circleTime M)) (n : ℕ) :
    AddCommGroup (actualCartanCycles (E:=E) M h n) :=
  @Submodule.addCommGroup ℂ (actualCartanCochainDegree (E:=E) M n) _
    (cartanDegreeGroup (E:=E) (M:=M) n) _
    (actualCartanCycles (E:=E) M h n)

end ActualComplexOrdinaryInstances

open scoped ActualComplexOrdinaryInstances

def hw23ActualComplexBaseCycles
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    Submodule ℂ (HW23ActualComplexBaseCochain act free n) :=
  LinearMap.ker (hw23ActualComplexBaseD act free n)

namespace ActualComplexOrdinaryInstances
scoped instance (priority := 2500) ordinaryCycleGroup
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    AddCommGroup (hw23ActualComplexBaseCycles act free n) :=
  @Submodule.addCommGroup ℂ (HW23ActualComplexBaseCochain act free n) _ _ _
    (hw23ActualComplexBaseCycles act free n)
end ActualComplexOrdinaryInstances

def hw23ActualComplexBaseBoundaryIntoCycles
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    HW23ActualComplexBaseCochain act free n →ₗ[ℂ] hw23ActualComplexBaseCycles act free (n+1) :=
  (hw23ActualComplexBaseD act free n).codRestrict _
    (fun u => LinearMap.mem_ker.mpr (hw23ActualComplexBaseD_square act free n u))

def hw23ActualComplexBaseBoundaries
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    (n : ℕ) → Submodule ℂ (hw23ActualComplexBaseCycles act free n)
  | 0 => ⊥
  | n+1 => LinearMap.range (hw23ActualComplexBaseBoundaryIntoCycles act free n)

abbrev HW23ActualComplexBaseDeRham
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :=
  hw23ActualComplexBaseCycles act free n ⧸ hw23ActualComplexBaseBoundaries act free n

def hw23ActualComplexBaseClass
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    hw23ActualComplexBaseCycles act free n →ₗ[ℂ] HW23ActualComplexBaseDeRham act free n :=
  (hw23ActualComplexBaseBoundaries act free n).mkQ

def hw23ActualComplexOrdinaryCycleIncl
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    hw23ActualComplexBaseCycles act free n →ₗ[ℂ]
      actualCartanCycles (E:=E) M (hw23StockCircle_time_smooth act) n := by
  let Z := hw23ActualComplexBaseCycles act free n
  let I0 := hw23ActualComplexOrdinaryInclusion act free n
  refine (I0.comp Z.subtype).codRestrict _ ?_
  intro v
  apply LinearMap.mem_ker.mpr
  change actualCartanDegreeD (E:=E) M (hw23StockCircle_time_smooth act) n (I0 v.val) = 0
  have hv : hw23ActualComplexBaseD act free n v.val = 0 := LinearMap.mem_ker.mp v.property
  rw [hw23ActualComplexOrdinaryInclusion_chain,hv,map_zero]

theorem hw23ActualComplexOrdinaryCycleIncl_boundaries
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (v : hw23ActualComplexBaseCycles act free n)
    (hv : v ∈ hw23ActualComplexBaseBoundaries act free n) :
    hw23ActualComplexOrdinaryCycleIncl act free n v ∈
      actualCartanBoundaries (E:=E) M (hw23StockCircle_time_smooth act) n := by
  cases n with
  | zero =>
    have hz := (Submodule.mem_bot ℂ).mp hv
    rw [hz,map_zero]
    exact Submodule.zero_mem _
  | succ n =>
    change v ∈ LinearMap.range (hw23ActualComplexBaseBoundaryIntoCycles act free n) at hv
    rcases hv with ⟨u, rfl⟩
    change _ ∈ LinearMap.range (actualCartanBoundaryIntoCycles (E:=E) M (hw23StockCircle_time_smooth act) n)
    refine ⟨hw23ActualComplexOrdinaryInclusion act free n u, ?_⟩
    apply Subtype.ext
    exact hw23ActualComplexOrdinaryInclusion_chain act free n u

/-- The induced class map for the canonical π* tensor-one inclusion,
with the original Cartan cohomology as its actual codomain. -/
def hw23ActualComplexOrdinaryClassIncl
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    HW23ActualComplexBaseDeRham act free n →ₗ[ℂ]
      actualCartanCohomology (E:=E) M (hw23StockCircle_time_smooth act) n := by
  let F := (actualCartanClass (E:=E) M (hw23StockCircle_time_smooth act) n).comp
    (hw23ActualComplexOrdinaryCycleIncl act free n)
  refine (hw23ActualComplexBaseBoundaries act free n).liftQ F ?_
  intro v hv
  apply LinearMap.mem_ker.mpr
  change Submodule.Quotient.mk (hw23ActualComplexOrdinaryCycleIncl act free n v) =
    (0 : actualCartanCohomology (E:=E) M (hw23StockCircle_time_smooth act) n)
  rw [Submodule.Quotient.mk_eq_zero]
  exact hw23ActualComplexOrdinaryCycleIncl_boundaries act free n v hv

theorem hw23ActualComplexOrdinaryClassIncl_apply
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (v : hw23ActualComplexBaseCycles act free n) :
    hw23ActualComplexOrdinaryClassIncl act free n (hw23ActualComplexBaseClass act free n v) =
      actualCartanClass (E:=E) M (hw23StockCircle_time_smooth act) n
        (hw23ActualComplexOrdinaryCycleIncl act free n v) := rfl

#print axioms hw23ActualComplexOrdinaryCycleIncl_boundaries
#print axioms hw23ActualComplexOrdinaryClassIncl_apply
end CannasHarness.HW23
