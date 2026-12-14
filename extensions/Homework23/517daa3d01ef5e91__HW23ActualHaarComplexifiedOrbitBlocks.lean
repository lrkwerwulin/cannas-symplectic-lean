import CannasHarness.HW23ActualCartanExponentDegreeParts
import CannasHarness.HW23ActualOrbitHaarLinearForms

/-! Apply the actual Haar split separately to the actual real and
imaginary coefficient. The two outputs are precisely the same-degree
complexified ordinary quotient form and the one-degree-lower one. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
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
local notation "Forms" => invariantForms IM M
local notation "Pure" => formDegree IM M Forms

private def interchange {A B : Type} [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] :
    ((A × B) × (A × B)) ≃ₗ[ℝ] ((A × A) × (B × B)) where
  toFun c := ((c.1.1,c.2.1),(c.1.2,c.2.2))
  invFun c := ((c.1.1,c.2.1),(c.1.2,c.2.2))
  left_inv c := by rcases c with ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl
  right_inv c := by rcases c with ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def hw23ActualHaarBlockComplexifiedPositive
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n j : ℕ) :
    hw23ActualHaarCoordBlock act G free (n+1+2*j) j ≃ₗ[ℝ]
      ((hw23ActualBaseHomogeneous act free (n+1) × hw23ActualBaseHomogeneous act free (n+1)) ×
       (hw23ActualBaseHomogeneous act free n × hw23ActualBaseHomogeneous act free n)) :=
  let e := hw23ActualHaarBasePositive act G free n
  (hw23ActualHaarBlockRealImag act G free (n+1) j).trans ((e.prodCongr e).trans interchange)

def hw23ActualHaarBlockComplexifiedZero
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (j : ℕ) :
    hw23ActualHaarCoordBlock act G free (0+2*j) j ≃ₗ[ℝ]
      (hw23ActualBaseHomogeneous act free 0 × hw23ActualBaseHomogeneous act free 0) :=
  let e := hw23ActualHaarBaseZero act free
  (hw23ActualHaarBlockRealImag act G free 0 j).trans (e.prodCongr e)

theorem hw23ActualHaarBlockComplexifiedPositive_values
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n j : ℕ)
    (t : hw23ActualHaarCoordBlock act G free (n+1+2*j) j) :
    let a := hw23ActualHaarBlockRealImag act G free (n+1) j t
    let r := hw23ActualHaarSplitPair act G free a.1
    let i := hw23ActualHaarSplitPair act G free a.2
    hw23ActualHaarBlockComplexifiedPositive act G free n j t = ((r.1,i.1),(r.2,i.2)) := by
  dsimp only [hw23ActualHaarBlockComplexifiedPositive]
  let a := hw23ActualHaarBlockRealImag act G free (n+1) j t
  let e := hw23ActualHaarBasePositive act G free n
  change (((e a.1).1,(e a.2).1),((e a.1).2,(e a.2).2)) = _
  rw [hw23ActualHaarBasePositive_apply,hw23ActualHaarBasePositive_apply]

theorem hw23ActualHaarBlockComplexifiedPositive_reconstruct
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n j : ℕ)
    (t : hw23ActualHaarCoordBlock act G free (n+1+2*j) j) :
    let c := hw23ActualHaarBlockComplexifiedPositive act G free n j t
    t.val = (hw23ActualHaarBaseMonomial act free c.1.1 j 1 +
      hw23ActualHaarVerticalMonomial act G free c.2.1 j 1) +
      (hw23ActualHaarBaseMonomial act free c.1.2 j Complex.I +
      hw23ActualHaarVerticalMonomial act G free c.2.2 j Complex.I) := by
  dsimp only
  rw [hw23ActualHaarBlockComplexifiedPositive_values]
  dsimp only
  let e := hw23ActualHaarBlockRealImag act G free (n+1) j
  let a := e t
  have h := congrArg Subtype.val (e.symm_apply_apply t)
  change hw23ActualCoeffEmbed j 1 a.1.val + hw23ActualCoeffEmbed j Complex.I a.2.val = t.val at h
  rw [←h,hw23ActualCoeffEmbed_apply,hw23ActualCoeffEmbed_apply]
  congr 1
  · have hr := hw23ActualHaarSplitPair_reconstruct act G free a.1
    dsimp only at hr
    rw [hr,TensorProduct.add_tmul]
    rfl
  · have hi := hw23ActualHaarSplitPair_reconstruct act G free a.2
    dsimp only at hi
    rw [hi,TensorProduct.add_tmul]
    rfl

theorem hw23ActualHaarBlockComplexifiedZero_reconstruct
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (j : ℕ)
    (t : hw23ActualHaarCoordBlock act G free (0+2*j) j) :
    let c := hw23ActualHaarBlockComplexifiedZero act G free j t
    t.val = hw23ActualHaarBaseMonomial act free c.1 j 1 +
      hw23ActualHaarBaseMonomial act free c.2 j Complex.I := by
  dsimp only
  let e := hw23ActualHaarBlockRealImag act G free 0 j
  let b := hw23ActualHaarBaseZero act free
  let a := e t
  have h := congrArg Subtype.val (e.symm_apply_apply t)
  change hw23ActualCoeffEmbed j 1 a.1.val + hw23ActualCoeffEmbed j Complex.I a.2.val = t.val at h
  have hu := congrArg Subtype.val (b.symm_apply_apply a.1)
  have hv := congrArg Subtype.val (b.symm_apply_apply a.2)
  rw [hw23ActualHaarBaseZero_inverse] at hu hv
  rw [←h,hw23ActualCoeffEmbed_apply,hw23ActualCoeffEmbed_apply,←hu,←hv]
  rfl

#print axioms hw23ActualHaarBlockComplexifiedPositive_values
#print axioms hw23ActualHaarBlockComplexifiedPositive_reconstruct
#print axioms hw23ActualHaarBlockComplexifiedZero_reconstruct
end CannasHarness.HW23
