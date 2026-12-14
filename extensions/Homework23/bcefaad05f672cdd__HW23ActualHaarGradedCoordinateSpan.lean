import CannasHarness.HW23ActualHaarCartanMonomials

/-! The same original total-degree submodule is spanned by the actual
homogeneous quotient pullbacks and the actual Haar connection wedged with
them. The geometric degrees of the two types differ by one. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped ContDiff Manifold TensorProduct
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Forms" => invariantForms IM M
local notation "Cartan" => equivariant IM M
local notation "Pure" => formDegree IM M Forms

def hw23ActualHaarBaseMonomial
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {i : ℕ} (b : HW23ActualBasePure act free i) (j : ℕ) (c : ℂ) : Cartan :=
  (hw23ActualBasePure_pull act free b).val ⊗ₜ[ℝ] monomial j c

def hw23ActualHaarVerticalMonomial
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {i : ℕ} (b : HW23ActualBasePure act free i) (j : ℕ) (c : ℂ) : Cartan :=
  ((hw23ActualHaarNativeOne act G free).val *
    (hw23ActualBasePure_pull act free b).val) ⊗ₜ[ℝ] monomial j c

def hw23ActualHaarCoordGenerators
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n j : ℕ) : Set Cartan :=
  {t | (∃ (i : ℕ) (b : HW23ActualBasePure act free i) (c : ℂ),
      i+2*j=n ∧ t=hw23ActualHaarBaseMonomial act free b j c) ∨
    (∃ (i : ℕ) (b : HW23ActualBasePure act free i) (c : ℂ),
      i+1+2*j=n ∧ t=hw23ActualHaarVerticalMonomial act G free b j c)}

def hw23ActualHaarCoordBlock
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n j : ℕ) : Submodule ℝ Cartan :=
  Submodule.span ℝ (hw23ActualHaarCoordGenerators act G free n j)

theorem hw23ActualHaarCoordGenerators_degree
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n j : ℕ} {t : Cartan} (ht : t ∈ hw23ActualHaarCoordGenerators act G free n j) :
    t ∈ totalDegree IM M n := by
  change (∃ (i : ℕ) (b : HW23ActualBasePure act free i) (c : ℂ), i+2*j=n ∧ t=hw23ActualHaarBaseMonomial act free b j c) ∨
    (∃ (i : ℕ) (b : HW23ActualBasePure act free i) (c : ℂ), i+1+2*j=n ∧ t=hw23ActualHaarVerticalMonomial act G free b j c) at ht
  rcases ht with ⟨i,b,c,hi,rfl⟩ | ⟨i,b,c,hi,rfl⟩
  · rw [←hi]
    exact pure_monomial Pure (hw23ActualBasePure_pull act free b).property j c
  · rw [←hi]
    let θ := hw23ActualHaarNativeOne act G free
    let a := hw23ActualBasePure_pull act free b
    have ha : θ.val * a.val ∈ Pure (i+1) := fun p => by
      change θ.val.val p * a.val.val p ∈ ⋀[ℝ]^(i+1) _
      simpa only [Nat.add_comm 1 i] using fibre_wedge (θ.property p) (a.property p)
    exact pure_monomial Pure ha j c

theorem hw23ActualHaarCoordBlock_le_degree
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n j : ℕ) :
    hw23ActualHaarCoordBlock act G free n j ≤ totalDegree IM M n := by
  exact Submodule.span_le.mpr fun _ h => hw23ActualHaarCoordGenerators_degree act G free h

theorem hw23ActualHaarCoordBlock_contains_monomial
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {i j n : ℕ} (h : i+2*j=n) (a : Pure i) (c : ℂ) :
    a.val ⊗ₜ[ℝ] monomial j c ∈ hw23ActualHaarCoordBlock act G free n j := by
  cases i with
  | zero =>
    obtain ⟨b,hb,_⟩ := hw23ActualHaarSplit_zero_unique act free a
    refine Submodule.subset_span (Or.inl ⟨0,b,c,h,?_⟩)
    exact congrArg (fun f : Forms => f ⊗ₜ[ℝ] monomial j c) hb
  | succ i =>
    let bs := hw23ActualHaarSplitPair act G free a
    have ha := hw23ActualHaarSplitPair_reconstruct act G free a
    dsimp only at ha
    rw [ha,TensorProduct.add_tmul]
    refine Submodule.add_mem _ (Submodule.subset_span (Or.inl ⟨i+1,bs.1,c,h,rfl⟩))
      (Submodule.subset_span (Or.inr ⟨i,bs.2,c,h,rfl⟩))

#print axioms hw23ActualHaarCoordGenerators_degree
#print axioms hw23ActualHaarCoordBlock_le_degree
#print axioms hw23ActualHaarCoordBlock_contains_monomial
end CannasHarness.HW23
