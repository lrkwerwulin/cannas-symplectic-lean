import CannasHarness.HW23ActualOrbitHaarLinearForms
import Mathlib.LinearAlgebra.TensorProduct.Associator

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

namespace OrdinaryComplex

variable {A : Type} [AddCommGroup A] [Module ℝ A]

private def tensorComponent (f : ℂ →ₗ[ℝ] ℝ) : (ℂ ⊗[ℝ] A) →ₗ[ℝ] A :=
  (TensorProduct.lid ℝ A).toLinearMap.comp (TensorProduct.map f (LinearMap.id : A →ₗ[ℝ] A))

private theorem tensorComponent_tmul (f : ℂ →ₗ[ℝ] ℝ) (z : ℂ) (a : A) :
    tensorComponent f (z ⊗ₜ[ℝ] a) = f z • a := by
  unfold tensorComponent
  rw [LinearMap.comp_apply,TensorProduct.map_tmul,LinearMap.id_apply,LinearEquiv.coe_coe]
  exact TensorProduct.lid_tmul a (f z)

def tensorRealImag : (ℂ ⊗[ℝ] A) →ₗ[ℝ] A × A :=
  (tensorComponent Complex.reCLM.toLinearMap).prod (tensorComponent Complex.imCLM.toLinearMap)

theorem tensorRealImag_tmul (z : ℂ) (a : A) :
    tensorRealImag (z ⊗ₜ[ℝ] a) = (z.re • a, z.im • a) :=
  Prod.ext (tensorComponent_tmul Complex.reCLM.toLinearMap z a)
    (tensorComponent_tmul Complex.imCLM.toLinearMap z a)

def realImagToTensor : A × A →ₗ[ℝ] ℂ ⊗[ℝ] A :=
  ((TensorProduct.mk ℝ ℂ A 1).comp (LinearMap.fst ℝ A A)) +
    ((TensorProduct.mk ℝ ℂ A Complex.I).comp (LinearMap.snd ℝ A A))

theorem realImagToTensor_apply (v : A × A) :
    realImagToTensor v = (1 : ℂ) ⊗ₜ[ℝ] v.1 + Complex.I ⊗ₜ[ℝ] v.2 := rfl

theorem realImagToTensor_inverse (u : ℂ ⊗[ℝ] A) :
    realImagToTensor (tensorRealImag u) = u := by
  induction u using TensorProduct.induction_on with
  | zero => rw [map_zero,map_zero]
  | add x y hx hy => rw [map_add,map_add,hx,hy]
  | tmul z a =>
    rw [tensorRealImag_tmul,realImagToTensor_apply,TensorProduct.tmul_smul,TensorProduct.tmul_smul]
    change ((z.re • (1:ℂ)) ⊗ₜ[ℝ] a) + ((z.im • Complex.I) ⊗ₜ[ℝ] a) = _
    rw [←TensorProduct.add_tmul]
    have h : z.re • (1:ℂ) + z.im • Complex.I = z := by
      change (z.re:ℂ)*1 + (z.im:ℂ)*Complex.I = z
      rw [mul_one]
      exact Complex.re_add_im z
    rw [h]

theorem tensorRealImag_inverse (w : A × A) :
    tensorRealImag (realImagToTensor w) = w := by
  rcases w with ⟨a,b⟩
  rw [realImagToTensor_apply,map_add,tensorRealImag_tmul,tensorRealImag_tmul]
  exact Prod.ext (by simp) (by simp)

def tensorRealImagEquiv : (ℂ ⊗[ℝ] A) ≃ₗ[ℝ] A × A where
  toFun := tensorRealImag
  invFun := realImagToTensor
  left_inv := realImagToTensor_inverse
  right_inv := tensorRealImag_inverse
  map_add' := tensorRealImag.map_add
  map_smul' := tensorRealImag.map_smul

#print axioms tensorRealImag_tmul
#print axioms realImagToTensor_apply
#print axioms realImagToTensor_inverse
#print axioms tensorRealImag_inverse

end OrdinaryComplex

/-- The genuine smooth homogeneous quotient forms with complex scalar
coefficients, realized with the canonical left ℂ tensor structure. -/
abbrev HW23ActualComplexBaseCochain
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :=
  ℂ ⊗[ℝ] hw23ActualBaseHomogeneous act free n

def hw23ActualComplexBaseCochain_parts
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    HW23ActualComplexBaseCochain act free n ≃ₗ[ℝ]
      hw23ActualBaseHomogeneous act free n × hw23ActualBaseHomogeneous act free n :=
  OrdinaryComplex.tensorRealImagEquiv

theorem hw23ActualComplexBaseCochain_parts_tmul
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (z : ℂ) (a : hw23ActualBaseHomogeneous act free n) :
    hw23ActualComplexBaseCochain_parts act free n (z ⊗ₜ[ℝ] a) =
      (z.re • a,z.im • a) := OrdinaryComplex.tensorRealImag_tmul z a

#print axioms hw23ActualComplexBaseCochain_parts_tmul
end CannasHarness.HW23
