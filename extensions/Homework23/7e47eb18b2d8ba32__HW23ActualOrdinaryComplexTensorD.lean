import CannasHarness.HW23ActualOrdinaryComplexTensorCoefficients
import CannasHarness.HW23ActualOrbitDeRhamLaws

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

/-- Complex linearization of the very same ordinary quotient d. No
differential on an unrelated abstract complex is used. -/
def hw23ActualComplexBaseD
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    HW23ActualComplexBaseCochain act free n →ₗ[ℂ] HW23ActualComplexBaseCochain act free (n+1) := by
  let f : HW23ActualComplexBaseCochain act free n →ₗ[ℝ] HW23ActualComplexBaseCochain act free (n+1) :=
    TensorProduct.map (LinearMap.id : ℂ →ₗ[ℝ] ℂ) (hw23ActualBasePureDLinear act free n)
  refine { toFun := f, map_add' := f.map_add, map_smul' := ?_ }
  intro z t
  change f (z • t) = z • f t
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | tmul u a =>
    change f ((z • u) ⊗ₜ[ℝ] a) = z • f (u ⊗ₜ[ℝ] a)
    unfold f
    rw [TensorProduct.map_tmul,TensorProduct.map_tmul,LinearMap.id_apply,
      LinearMap.id_apply,TensorProduct.smul_tmul']
  | add a b ha hb => rw [smul_add,map_add,ha,hb,map_add,smul_add]

theorem hw23ActualComplexBaseD_tmul
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (z : ℂ) (w : hw23ActualBaseHomogeneous act free n) :
    hw23ActualComplexBaseD act free n (z ⊗ₜ[ℝ] w) =
      z ⊗ₜ[ℝ] (hw23ActualBasePureDLinear act free n w) :=
  TensorProduct.map_tmul _ _ _ _

theorem hw23ActualComplexBaseD_square
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (t : HW23ActualComplexBaseCochain act free n) :
    hw23ActualComplexBaseD act free (n+1) (hw23ActualComplexBaseD act free n t) = 0 := by
  let d := hw23ActualComplexBaseD act free n
  let e := hw23ActualComplexBaseD act free (n+1)
  change e (d t) = 0
  induction t using TensorProduct.induction_on with
  | zero => rw [d.map_zero,e.map_zero]
  | tmul z a => rw [hw23ActualComplexBaseD_tmul,hw23ActualComplexBaseD_tmul,
      hw23ActualOrbitDeRham_square,TensorProduct.tmul_zero]
  | add a b ha hb => rw [d.map_add,e.map_add,ha,hb,zero_add]

/-- Back to the existing true real/imaginary coefficient model used in
the verified E/I/H. -/
def hw23ActualComplexBaseCochain_coords
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    HW23ActualComplexBaseCochain act free n ≃ₗ[ℝ] hw23ActualQuotientPairGrade act free n :=
  (hw23ActualComplexBaseCochain_parts act free n).trans (hw23ActualQuotientPairGrade_ofNatEquiv act free n)

theorem hw23ActualComplexBaseD_coords
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (t : HW23ActualComplexBaseCochain act free n) :
    hw23ActualComplexBaseCochain_coords act free (n+1) (hw23ActualComplexBaseD act free n t) =
      hw23ActualPairDLinear act free n (hw23ActualComplexBaseCochain_coords act free n t) := by
  let d := hw23ActualComplexBaseD act free n
  let e := hw23ActualComplexBaseCochain_coords act free n
  let f := hw23ActualComplexBaseCochain_coords act free (n+1)
  let D := hw23ActualPairDLinear act free n
  change f (d t) = D (e t)
  induction t using TensorProduct.induction_on with
  | zero => rw [d.map_zero,f.map_zero,e.map_zero,D.map_zero]
  | add a b ha hb => rw [d.map_add,f.map_add,ha,hb,e.map_add,D.map_add]
  | tmul z a =>
    let e0 := hw23ActualQuotientPairGrade_ofNatEquiv act free n
    let e1 := hw23ActualQuotientPairGrade_ofNatEquiv act free (n+1)
    let p := hw23ActualComplexBaseCochain_parts act free n
    let p1 := hw23ActualComplexBaseCochain_parts act free (n+1)
    let d0 := hw23ActualBasePureDLinear act free n
    change e1 (p1 (d (z ⊗ₜ[ℝ] a))) = D (e0 (p (z ⊗ₜ[ℝ] a)))
    rw [hw23ActualComplexBaseD_tmul,hw23ActualComplexBaseCochain_parts_tmul,
      hw23ActualComplexBaseCochain_parts_tmul,hw23ActualPairDLinear_real_imag]
    exact congrArg e1 (Prod.ext (d0.map_smul z.re a).symm (d0.map_smul z.im a).symm)

#print axioms hw23ActualComplexBaseD_tmul
#print axioms hw23ActualComplexBaseD_square
#print axioms hw23ActualComplexBaseD_coords
end CannasHarness.HW23
