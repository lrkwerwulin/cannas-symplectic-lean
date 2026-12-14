import CannasHarness.HW23ActualOrdinaryComplexTensorD
import CannasHarness.HW23ActualHaarOriginalOrdinaryInclPullback
import CannasHarness.HW23ActualGradedCartanCohomology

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
open HW23ComplexScalar

private def ordinaryComplexInclReal
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    HW23ActualComplexBaseCochain act free n →ₗ[ℝ] equivariant IM M := by
  let A := hw23ActualBaseHomogeneous act free n
  let p := (formDegree IM M (invariantForms IM M) n).subtype.comp (hw23ActualBasePullLinear act free n)
  let c : ℂ →ₗ[ℝ] Polynomial ℂ := (Polynomial.CAlgHom (R:=ℝ) (A:=ℂ)).toLinearMap
  exact (TensorProduct.map p c).comp (TensorProduct.comm ℝ ℂ A).toLinearMap

private theorem ordinaryComplexInclReal_tmul
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (z : ℂ) (a : hw23ActualBaseHomogeneous act free n) :
    ordinaryComplexInclReal act free n (z ⊗ₜ[ℝ] a) =
      (hw23ActualBasePure_pull act free a).val ⊗ₜ[ℝ] Polynomial.C z := by
  unfold ordinaryComplexInclReal
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,TensorProduct.comm_tmul,TensorProduct.map_tmul]
  rfl

private def ordinaryComplexInclAmbient
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    HW23ActualComplexBaseCochain act free n →ₗ[ℂ] equivariant IM M := by
  let f := ordinaryComplexInclReal act free n
  refine {toFun:=f,map_add':=f.map_add,map_smul':=?_}
  intro z t
  change f (z • t) = z • f t
  induction t using TensorProduct.induction_on with
  | zero => rw [smul_zero,map_zero,smul_zero]
  | tmul u a =>
    change f ((z*u) ⊗ₜ[ℝ] a) = z • f (u ⊗ₜ[ℝ] a)
    rw [ordinaryComplexInclReal_tmul,ordinaryComplexInclReal_tmul,complex_smul_tmul]
    exact congrArg (((hw23ActualBasePure_pull act free a).val) ⊗ₜ[ℝ] ·)
      ((show Polynomial.C (z*u) = Polynomial.C z * Polynomial.C u from Polynomial.C_mul).trans
         (Polynomial.C_mul' z (Polynomial.C u)))
  | add a b ha hb => rw [smul_add,map_add,ha,hb,map_add,smul_add]

/-- The book's π* tensor the constant-polynomial embedding, directly as
a complex-linear map into its literal total-degree complex. -/
def hw23ActualComplexOrdinaryInclusion
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    HW23ActualComplexBaseCochain act free n →ₗ[ℂ] actualCartanCochainDegree (E:=E) M n := by
  let f := ordinaryComplexInclAmbient act free n
  refine f.codRestrict _ ?_
  intro t
  change ordinaryComplexInclReal act free n t ∈ actualCartanCochainDegree (E:=E) M n
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
  | tmul z a =>
    rw [ordinaryComplexInclReal_tmul]
    apply (mem_actualCartanCochainDegree_iff (E:=E) M n _).2
    change ((hw23ActualBasePure_pull act free a).val ⊗ₜ[ℝ] Polynomial.C z) ∈
      pure (formDegree IM M (invariantForms IM M)) n
    have hp := pure_monomial (formDegree IM M (invariantForms IM M))
      (hw23ActualBasePure_pull act free a).property 0 z
    simpa only [Polynomial.monomial_zero_left,mul_zero,add_zero] using hp

theorem hw23ActualComplexOrdinaryInclusion_tmul
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (z : ℂ) (a : hw23ActualBaseHomogeneous act free n) :
    (hw23ActualComplexOrdinaryInclusion act free n (z ⊗ₜ[ℝ] a)).val =
      (hw23ActualBasePure_pull act free a).val ⊗ₜ[ℝ] Polynomial.C z :=
  ordinaryComplexInclReal_tmul act free n z a

theorem hw23ActualComplexOrdinaryInclusion_chain
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (t : HW23ActualComplexBaseCochain act free n) :
    actualCartanDegreeD (E:=E) M (hw23StockCircle_time_smooth act) n
      (hw23ActualComplexOrdinaryInclusion act free n t) =
      hw23ActualComplexOrdinaryInclusion act free (n+1) (hw23ActualComplexBaseD act free n t) := by
  let h := hw23StockCircle_time_smooth act
  let D := actualCartanDegreeD (E:=E) M h n
  let I0 := hw23ActualComplexOrdinaryInclusion act free n
  let I1 := hw23ActualComplexOrdinaryInclusion act free (n+1)
  let d := hw23ActualComplexBaseD act free n
  change D (I0 t) = I1 (d t)
  induction t using TensorProduct.induction_on with
  | zero => rw [I0.map_zero,D.map_zero,d.map_zero,I1.map_zero]
  | add a b ha hb => rw [I0.map_add,D.map_add,ha,hb,d.map_add,I1.map_add]
  | tmul z a =>
    apply Subtype.ext
    change (actualCartanDegreeD (E:=E) M h n (I0 (z ⊗ₜ[ℝ] a))).val = _
    rw [actualCartanDegreeD_val,hw23ActualComplexOrdinaryInclusion_tmul,
      actualCartanDifferential_tmul,hw23ActualComplexBaseD_tmul,
      hw23ActualComplexOrdinaryInclusion_tmul]
    have hz : actualCartanContraction M h (hw23ActualBasePure_pull act free a).val = 0 :=
      (hw23OriginalHorizontal_iff_actualContraction h (hw23ActualBasePure_pull act free a)).mp
        (hw23ActualBasePure_pull_horizontal act free a)
    rw [hz,TensorProduct.zero_tmul]
    let K : invariantForms IM M := (actualCartanOrdinary M h) (hw23ActualBasePure_pull act free a).val
    have hD : K = (hw23ActualBasePure_pull act free ((hw23ActualBasePureDLinear act free n) a)).val :=
      hw23ActualBasePure_pull_d act free a
    exact (sub_zero (K ⊗ₜ[ℝ] Polynomial.C z)).trans
      (congrArg (· ⊗ₜ[ℝ] Polynomial.C z) hD)

#print axioms hw23ActualComplexOrdinaryInclusion_tmul
#print axioms hw23ActualComplexOrdinaryInclusion_chain
end CannasHarness.HW23
