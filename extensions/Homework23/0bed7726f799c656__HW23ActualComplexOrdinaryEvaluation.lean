import CannasHarness.HW23ActualComplexOrdinaryGradeBoundary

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

/-- Evaluation after the *same* Cartan coordinate equivalence. Real
additivity is enough to prove bijectivity of the complex-linear inclusion. -/
def hw23ActualComplexOrdinaryEvaluation
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) :
    actualCartanCochainDegree (E:=E) M n →+ HW23ActualComplexBaseCochain act free n := by
  let ρ := hw23ActualComplexBaseCochain_coords act free n
  let E0 := hw23ActualHaarOrdinaryEval act G free n
  let φ := hw23ActualHaarTotalToFiniteColumns act G free n
  let view : actualCartanCochainDegree (E:=E) M n →+ totalDegree IM M n :=
    { toFun := hw23ActualRealCartanView n
      map_zero' := Subtype.ext rfl
      map_add' := fun _ _ => Subtype.ext rfl }
  exact ρ.symm.toLinearMap.toAddMonoidHom.comp
    (E0.toAddMonoidHom.comp (φ.toLinearMap.toAddMonoidHom.comp view))

theorem hw23ActualComplexOrdinaryEvaluation_coords
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (v : actualCartanCochainDegree (E:=E) M n) :
    hw23ActualComplexBaseCochain_coords act free n (hw23ActualComplexOrdinaryEvaluation act G free n v) =
      hw23ActualHaarOrdinaryEval act G free n
        (hw23ActualHaarTotalToFiniteColumns act G free n (hw23ActualRealCartanView n v)) := by
  let ρ := hw23ActualComplexBaseCochain_coords act free n
  change ρ (ρ.symm _) = _
  exact ρ.apply_symm_apply _

theorem hw23ActualComplexOrdinaryEvaluation_inclusion
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (t : HW23ActualComplexBaseCochain act free n) :
    hw23ActualComplexOrdinaryEvaluation act G free n
      (hw23ActualComplexOrdinaryInclusion act free n t) = t := by
  apply (hw23ActualComplexBaseCochain_coords act free n).injective
  rw [hw23ActualComplexOrdinaryEvaluation_coords,
    hw23ActualComplexOrdinaryInclusion_split_coordinates,hw23ActualHaarOrdinaryEvalIncl]

theorem hw23ActualComplexOrdinaryEvaluation_chain
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (v : actualCartanCochainDegree (E:=E) M n) :
    hw23ActualComplexOrdinaryEvaluation act G free (n+1)
      (actualCartanDegreeD (E:=E) M (hw23StockCircle_time_smooth act) n v) =
    hw23ActualComplexBaseD act free n (hw23ActualComplexOrdinaryEvaluation act G free n v) := by
  apply (hw23ActualComplexBaseCochain_coords act free (n+1)).injective
  apply Subtype.ext
  have h := hw23ActualComplexBaseD_coords_int act free n (hw23ActualComplexOrdinaryEvaluation act G free n v)
  rw [hw23ActualComplexOrdinaryEvaluation_coords] at h
  rw [hw23ActualComplexOrdinaryEvaluation_coords act G free (n+1) _,
    hw23ActualRealCartanView_D act n v,
    hw23ActualHaarTotalArrow_forward act G free n (hw23ActualRealCartanView n v)]
  let w := hw23ActualHaarTotalToFiniteColumns act G free n (hw23ActualRealCartanView n v)
  change (hw23ActualHaarOrdinaryEval act G free ((n:ℤ)+1)
    (hw23ActualFinitePairArrow act G free (n:ℤ) w)).val = _
  exact (congrArg Subtype.val (hw23ActualHaarOrdinaryEval_chain act G free (n:ℤ) w)).trans h.symm

#print axioms hw23ActualComplexOrdinaryEvaluation_coords
#print axioms hw23ActualComplexOrdinaryEvaluation_inclusion
#print axioms hw23ActualComplexOrdinaryEvaluation_chain
end CannasHarness.HW23
