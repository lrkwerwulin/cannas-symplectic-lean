import CannasHarness.HW23ActualHaarGradedCoordinateSpan
import Mathlib.Algebra.Polynomial.Coeff

/-! Genuine finite polynomial-exponent coordinates on the original Cartan
tensor. Nothing is added to the polynomial or exterior-algebra factors. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

def hw23RightPolynomialExponent (j : ℕ) : Polynomial ℂ →ₗ[ℝ] Polynomial ℂ :=
  (((Polynomial.lcoeff ℂ j).restrictScalars ℝ).smulRight ((X : Polynomial ℂ)^j))

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Forms" => invariantForms IM M
local notation "Cartan" => equivariant IM M
local notation "Pure" => formDegree IM M Forms

omit [FiniteDimensional ℝ E] [ContinuousConstSMul Circle M] [T2Space M] in
def hw23OriginalExponentProj (j : ℕ) : Cartan →ₗ[ℝ] Cartan :=
  TensorProduct.map LinearMap.id (hw23RightPolynomialExponent j)

omit [FiniteDimensional ℝ E] [ContinuousConstSMul Circle M] [T2Space M] in
theorem hw23OriginalExponentProj_monomial
    (j k : ℕ) (a : Forms) (c : ℂ) :
    hw23OriginalExponentProj (E:=E) (M:=M) j (a ⊗ₜ[ℝ] monomial k c) =
      if j=k then a ⊗ₜ[ℝ] monomial k c else 0 := by
  rw [hw23OriginalExponentProj,TensorProduct.map_tmul,LinearMap.id_apply]
  change (a ⊗ₜ[ℝ] ((monomial k c).coeff j • (X : ℂ[X])^j)) = _
  by_cases h : j=k
  · subst k
    rw [if_pos rfl,Polynomial.coeff_monomial,if_pos rfl,Polynomial.smul_X_eq_monomial]
  · rw [if_neg h,Polynomial.coeff_monomial,if_neg (Ne.symm h),zero_smul,TensorProduct.tmul_zero]

theorem hw23ActualHaarExponentProj_block
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n j : ℕ} {t : Cartan} (ht : t ∈ totalDegree IM M n) :
    hw23OriginalExponentProj j t ∈ hw23ActualHaarCoordBlock act G free n j := by
  change t ∈ pure Pure n at ht
  unfold pure at ht
  refine Submodule.span_induction (p:=fun t _ =>
    hw23OriginalExponentProj j t ∈ hw23ActualHaarCoordBlock act G free n j) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨i,k,a,c,h,ha,rfl⟩
    rw [hw23OriginalExponentProj_monomial]
    by_cases e : j=k
    · subst k
      rw [if_pos rfl]
      exact hw23ActualHaarCoordBlock_contains_monomial act G free h ⟨a,ha⟩ c
    · rw [if_neg e]
      exact Submodule.zero_mem _
  · rw [map_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [map_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    rw [map_smul]
    exact Submodule.smul_mem _ r hx

theorem hw23ActualHaarExponentProj_block_exact
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n k : ℕ} (j : ℕ) {t : Cartan} (ht : t ∈ hw23ActualHaarCoordBlock act G free n k) :
    hw23OriginalExponentProj j t = if j=k then t else 0 := by
  unfold hw23ActualHaarCoordBlock at ht
  refine Submodule.span_induction (p:=fun t _ => hw23OriginalExponentProj j t =
    if j=k then t else 0) ?_ ?_ ?_ ?_ ht
  · intro t ht
    change (∃ (i : ℕ) (b : HW23ActualBasePure act free i) (c : ℂ), i+2*k=n ∧ t=hw23ActualHaarBaseMonomial act free b k c) ∨
      (∃ (i : ℕ) (b : HW23ActualBasePure act free i) (c : ℂ), i+1+2*k=n ∧ t=hw23ActualHaarVerticalMonomial act G free b k c) at ht
    rcases ht with ⟨i,b,c,_,rfl⟩ | ⟨i,b,c,_,rfl⟩
    · exact hw23OriginalExponentProj_monomial j k _ c
    · exact hw23OriginalExponentProj_monomial j k _ c
  · rw [map_zero]
    split <;> rfl
  · intro x y _ _ hx hy
    rw [map_add,hx,hy]
    by_cases e : j=k <;> simp only [e,if_true,if_false,zero_add]
  · intro r x _ hx
    rw [map_smul,hx]
    by_cases e : j=k <;> simp only [e,if_true,if_false,smul_zero]

omit [FiniteDimensional ℝ E] [ContinuousConstSMul Circle M] [T2Space M] in
theorem hw23OriginalExponentProj_reconstruct {n : ℕ} {t : Cartan} (ht : t ∈ totalDegree IM M n) :
    (∑ j : Fin (n+1), hw23OriginalExponentProj j.val t) = t := by
  change t ∈ pure Pure n at ht
  unfold pure at ht
  refine Submodule.span_induction
    (p:=fun t _ => (∑ j : Fin (n+1), hw23OriginalExponentProj j.val t) = t)
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨i,k,a,c,h,_,rfl⟩
    have hk : k<n+1 := by omega
    let j : Fin (n+1) := ⟨k,hk⟩
    rw [Finset.sum_eq_single j]
    · exact (hw23OriginalExponentProj_monomial k k a c).trans (if_pos rfl)
    · intro b _ hb
      have e : b.val≠k := fun he => hb (Fin.ext he)
      exact (hw23OriginalExponentProj_monomial b.val k a c).trans (if_neg e)
    · simp
  · simp only [map_zero,Finset.sum_const_zero]
  · intro x y _ _ hx hy
    simp only [map_add,Finset.sum_add_distrib,hx,hy]
  · intro r x _ hx
    simp only [map_smul,← Finset.smul_sum,hx]

def hw23ActualHaarOriginalCoordinates
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    totalDegree IM M n ≃ₗ[ℝ] (∀ j : Fin (n+1), hw23ActualHaarCoordBlock act G free n j.val) where
  toFun t j := ⟨hw23OriginalExponentProj j.val t.val,
    hw23ActualHaarExponentProj_block act G free t.property⟩
  invFun f := ⟨∑ j, (f j).val,Submodule.sum_mem _ fun j _ =>
    hw23ActualHaarCoordBlock_le_degree act G free n j.val (f j).property⟩
  left_inv t := Subtype.ext (hw23OriginalExponentProj_reconstruct t.property)
  right_inv f := by
    funext j
    apply Subtype.ext
    change hw23OriginalExponentProj j.val (∑ k, (f k).val) = (f j).val
    rw [map_sum,Finset.sum_eq_single j]
    · exact (hw23ActualHaarExponentProj_block_exact act G free j.val (f j).property).trans (if_pos rfl)
    · intro k _ hk
      have e : j.val ≠ k.val := fun he => hk (Fin.ext he).symm
      exact (hw23ActualHaarExponentProj_block_exact act G free j.val (f k).property).trans (if_neg e)
    · simp
  map_add' x y := funext fun _ => Subtype.ext (LinearMap.map_add _ x.val y.val)
  map_smul' r x := funext fun _ => Subtype.ext (LinearMap.map_smul _ r x.val)

theorem hw23ActualHaarOriginalCoordinates_val
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (t : totalDegree IM M n) (j : Fin (n+1)) :
    (hw23ActualHaarOriginalCoordinates act G free n t j).val = hw23OriginalExponentProj j.val t.val :=
  rfl

#print axioms hw23OriginalExponentProj_monomial
#print axioms hw23ActualHaarExponentProj_block
#print axioms hw23ActualHaarExponentProj_block_exact
#print axioms hw23OriginalExponentProj_reconstruct
#print axioms hw23ActualHaarOriginalCoordinates_val
end CannasHarness.HW23
