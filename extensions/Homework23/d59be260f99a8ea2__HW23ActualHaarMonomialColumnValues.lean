import CannasHarness.HW23ActualHaarSingleExponentColumns
import CannasHarness.HW23ActualHaarComplexifiedBlockArrow

/-! Exact finite-column values of the true horizontal and vertical
Cartan generators. The two entries use real and imaginary components
of genuine quotient forms, not an abstract coefficient algebra. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000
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
local notation "Cartan" => equivariant IM M

def hw23ActualHaarHorizontalBlock
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) (a : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    hw23ActualHaarCoordBlock act G free (i+2*j) j :=
  ⟨hw23ActualHaarComplexHorizontal act free j a,Submodule.add_mem _ 
    (Submodule.subset_span (Or.inl ⟨i,a.1,1,rfl,rfl⟩))
    (Submodule.subset_span (Or.inl ⟨i,a.2,Complex.I,rfl,rfl⟩))⟩

def hw23ActualHaarVerticalBlock
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) (a : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    hw23ActualHaarCoordBlock act G free (i+1+2*j) j :=
  ⟨hw23ActualHaarComplexVertical act G free j a,Submodule.add_mem _
    (Submodule.subset_span (Or.inr ⟨i,a.1,1,rfl,rfl⟩))
    (Submodule.subset_span (Or.inr ⟨i,a.2,Complex.I,rfl,rfl⟩))⟩

private theorem pull_zero_val
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i : ℕ) :
    (hw23ActualBasePure_pull act free (0 : hw23ActualBaseHomogeneous act free i)).val = 0 :=
  congrArg Subtype.val ((hw23ActualBasePullLinear act free i).map_zero)

private theorem horizontal_zero
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i j : ℕ) :
    hw23ActualHaarComplexHorizontal act free j
      ((0,0) : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) = 0 := by
  unfold hw23ActualHaarComplexHorizontal hw23ActualHaarBaseMonomial
  simp only [pull_zero_val,TensorProduct.zero_tmul,zero_add]

private theorem vertical_zero
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i j : ℕ) :
    hw23ActualHaarComplexVertical act G free j
      ((0,0) : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) = 0 := by
  unfold hw23ActualHaarComplexVertical hw23ActualHaarVerticalMonomial
  simp only [pull_zero_val,mul_zero,TensorProduct.zero_tmul,zero_add]

theorem hw23ActualHaarJoinComplexifiedPositive_inverse_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i j : ℕ)
    (a : hw23ActualBaseHomogeneous act free (i+1) × hw23ActualBaseHomogeneous act free (i+1))
    (b : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    ((hw23ActualHaarBlockComplexifiedPositive act G free i j).symm (a,b)).val =
      hw23ActualHaarComplexHorizontal act free j a + hw23ActualHaarComplexVertical act G free j b := by
  let e := hw23ActualHaarBlockComplexifiedPositive act G free i j
  have h := hw23ActualHaarBlockComplexifiedPositive_reconstruct act G free i j (e.symm (a,b))
  change (e.symm (a,b)).val = (hw23ActualHaarBaseMonomial act free (e (e.symm (a,b))).1.1 j 1 +
      hw23ActualHaarVerticalMonomial act G free (e (e.symm (a,b))).2.1 j 1) +
    (hw23ActualHaarBaseMonomial act free (e (e.symm (a,b))).1.2 j Complex.I +
      hw23ActualHaarVerticalMonomial act G free (e (e.symm (a,b))).2.2 j Complex.I) at h
  rw [e.apply_symm_apply] at h
  rw [h]
  unfold hw23ActualHaarComplexHorizontal hw23ActualHaarComplexVertical
  abel

theorem hw23ActualHaarComplexifiedPositive_horizontal_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i j : ℕ)
    (a : hw23ActualBaseHomogeneous act free (i+1) × hw23ActualBaseHomogeneous act free (i+1)) :
    hw23ActualHaarBlockComplexifiedPositive act G free i j
      (hw23ActualHaarHorizontalBlock act G free (i+1) j a) = (a,0) := by
  let e := hw23ActualHaarBlockComplexifiedPositive act G free i j
  have h : e.symm (a,0) = hw23ActualHaarHorizontalBlock act G free (i+1) j a := by
    apply Subtype.ext
    rw [hw23ActualHaarJoinComplexifiedPositive_inverse_value]
    change hw23ActualHaarComplexHorizontal act free j a +
      hw23ActualHaarComplexVertical act G free j ((0,0) :
        hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) = _
    rw [vertical_zero,add_zero]
    rfl
  exact (congrArg e h).symm.trans (e.apply_symm_apply (a,0))

theorem hw23ActualHaarComplexifiedPositive_vertical_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i j : ℕ)
    (b : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    hw23ActualHaarBlockComplexifiedPositive act G free i j
      (hw23ActualHaarVerticalBlock act G free i j b) = (0,b) := by
  let e := hw23ActualHaarBlockComplexifiedPositive act G free i j
  have h : e.symm (0,b) = hw23ActualHaarVerticalBlock act G free i j b := by
    apply Subtype.ext
    rw [hw23ActualHaarJoinComplexifiedPositive_inverse_value]
    change hw23ActualHaarComplexHorizontal act free j ((0,0) :
        hw23ActualBaseHomogeneous act free (i+1) × hw23ActualBaseHomogeneous act free (i+1)) +
      hw23ActualHaarComplexVertical act G free j b = _
    rw [horizontal_zero,zero_add]
    rfl
  exact (congrArg e h).symm.trans (e.apply_symm_apply (0,b))

theorem hw23ActualHaarComplexifiedZero_horizontal_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (j : ℕ)
    (a : hw23ActualBaseHomogeneous act free 0 × hw23ActualBaseHomogeneous act free 0) :
    hw23ActualHaarBlockComplexifiedZero act G free j
      (hw23ActualHaarHorizontalBlock act G free 0 j a) = a := by
  let e := hw23ActualHaarBlockComplexifiedZero act G free j
  have h := hw23ActualHaarBlockComplexifiedZero_reconstruct act G free j (e.symm a)
  change (e.symm a).val = hw23ActualHaarComplexHorizontal act free j (e (e.symm a)) at h
  rw [e.apply_symm_apply] at h
  have he : e.symm a = hw23ActualHaarHorizontalBlock act G free 0 j a := Subtype.ext h
  exact (congrArg e he).symm.trans (e.apply_symm_apply a)

#print axioms hw23ActualHaarJoinComplexifiedPositive_inverse_value
#print axioms hw23ActualHaarComplexifiedPositive_horizontal_value
#print axioms hw23ActualHaarComplexifiedPositive_vertical_value
#print axioms hw23ActualHaarComplexifiedZero_horizontal_value

end CannasHarness.HW23
