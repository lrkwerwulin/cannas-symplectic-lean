import CannasHarness.HW23ActualHaarComplexifiedOrbitBlocks
import CannasHarness.HW23ActualCartanComplexCoefficientAction

/-! Both actual quotient coefficients receive the original complex scalar
action, with its true real-imaginary multiplication matrix. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct CannasHarness.HW23ComplexScalar
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates HW23ComplexScalar

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Forms" => invariantForms IM M
local notation "Pure" => formDegree IM M Forms
local notation "Cartan" => equivariant IM M

theorem hw23ActualHaarBlock_complex_smul_mem
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n j : ℕ) (z : ℂ) {t : Cartan} (ht : t ∈ hw23ActualHaarCoordBlock act G free n j) :
    z • t ∈ hw23ActualHaarCoordBlock act G free n j := by
  refine Submodule.span_induction
    (p:=fun t _ => z • t ∈ hw23ActualHaarCoordBlock act G free n j) ?_ ?_ ?_ ?_ ht
  · intro u hu
    change (∃ (i : ℕ) (b : HW23ActualBasePure act free i) (c : ℂ), i+2*j=n ∧
      u=hw23ActualHaarBaseMonomial act free b j c) ∨
      (∃ (i : ℕ) (b : HW23ActualBasePure act free i) (c : ℂ), i+1+2*j=n ∧
      u=hw23ActualHaarVerticalMonomial act G free b j c) at hu
    rcases hu with ⟨i,b,c,h,rfl⟩ | ⟨i,b,c,h,rfl⟩
    · unfold hw23ActualHaarBaseMonomial
      rw [complex_smul_tmul,Polynomial.smul_monomial,smul_eq_mul]
      exact Submodule.subset_span (Or.inl ⟨i,b,z*c,h,rfl⟩)
    · unfold hw23ActualHaarVerticalMonomial
      rw [complex_smul_tmul,Polynomial.smul_monomial,smul_eq_mul]
      exact Submodule.subset_span (Or.inr ⟨i,b,z*c,h,rfl⟩)
  · rw [smul_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [smul_add]
    exact Submodule.add_mem _ hx hy
  · intro r x _ hx
    change complexCoefficients (A:=Forms) z * (r • x) ∈ hw23ActualHaarCoordBlock act G free n j
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ r hx

theorem hw23ActualHaarBlockRealImag_complex_smul
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) (z : ℂ) (t : hw23ActualHaarCoordBlock act G free (i+2*j) j) :
    let a := hw23ActualHaarBlockRealImag act G free i j t
    hw23ActualHaarBlockRealImag act G free i j
      ⟨z • t.val,hw23ActualHaarBlock_complex_smul_mem act G free _ _ z t.property⟩ =
      (z.re • a.1 - z.im • a.2, z.re • a.2 + z.im • a.1) := by
  dsimp only
  apply Prod.ext <;> apply Subtype.ext
  · exact hw23ActualCoeffWith_real_complex_smul j z t.val
  · exact hw23ActualCoeffWith_imag_complex_smul j z t.val

theorem hw23ActualHaarBlockComplexifiedPositive_complex_smul
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n j : ℕ) (z : ℂ) (t : hw23ActualHaarCoordBlock act G free (n+1+2*j) j) :
    let c := hw23ActualHaarBlockComplexifiedPositive act G free n j t
    hw23ActualHaarBlockComplexifiedPositive act G free n j
      ⟨z • t.val,hw23ActualHaarBlock_complex_smul_mem act G free _ _ z t.property⟩ =
      ((z.re • c.1.1 + (-z.im) • c.1.2,z.re • c.1.2 + z.im • c.1.1),
        (z.re • c.2.1 + (-z.im) • c.2.2,z.re • c.2.2 + z.im • c.2.1)) := by
  let f := hw23ActualHaarBlockRealImag act G free (n+1) j
  let a := f t
  let e := hw23ActualHaarBasePositive act G free n
  let u := f ⟨z • t.val,hw23ActualHaarBlock_complex_smul_mem act G free _ _ z t.property⟩
  have hr : z.re • a.1 - z.im • a.2 = z.re • a.1 + (-z.im) • a.2 := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    change z.re • a.1.val.val p - z.im • a.2.val.val p =
      z.re • a.1.val.val p + (-z.im) • a.2.val.val p
    rw [neg_smul,sub_eq_add_neg]
  have hu : u = (z.re • a.1 + (-z.im) • a.2,z.re • a.2+z.im • a.1) :=
    (hw23ActualHaarBlockRealImag_complex_smul act G free (n+1) j z t).trans
      (congrArg (fun w => (w,z.re • a.2 + z.im • a.1)) hr)
  change (((e u.1).1,(e u.2).1),((e u.1).2,(e u.2).2)) =
    ((z.re • (e a.1).1 + (-z.im) • (e a.2).1,z.re • (e a.2).1 + z.im • (e a.1).1),
      (z.re • (e a.1).2 + (-z.im) • (e a.2).2,z.re • (e a.2).2 + z.im • (e a.1).2))
  have eh₁ : e u.1 = z.re • e a.1 + (-z.im) • e a.2 := by
    rw [hu]
    change e (z.re • a.1 + (-z.im) • a.2) = _
    rw [e.map_add,e.map_smul,e.map_smul]
  have eh₂ : e u.2 = z.re • e a.2 + z.im • e a.1 := by
    rw [hu]
    change e (z.re • a.2 + z.im • a.1) = _
    rw [e.map_add,e.map_smul,e.map_smul]
  exact congrArg₂ (fun (r i : hw23ActualBaseHomogeneous act free (n+1) ×
    hw23ActualBaseHomogeneous act free n) => ((r.1,i.1),(r.2,i.2))) eh₁ eh₂

theorem hw23ActualHaarBlockComplexifiedZero_complex_smul
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (j : ℕ) (z : ℂ) (t : hw23ActualHaarCoordBlock act G free (0+2*j) j) :
    let c := hw23ActualHaarBlockComplexifiedZero act G free j t
    hw23ActualHaarBlockComplexifiedZero act G free j
      ⟨z • t.val,hw23ActualHaarBlock_complex_smul_mem act G free _ _ z t.property⟩ =
      (z.re • c.1 + (-z.im) • c.2,z.re • c.2 + z.im • c.1) := by
  let f := hw23ActualHaarBlockRealImag act G free 0 j
  let a := f t
  let e := hw23ActualHaarBaseZero act free
  let u := f ⟨z • t.val,hw23ActualHaarBlock_complex_smul_mem act G free _ _ z t.property⟩
  have hr : z.re • a.1 - z.im • a.2 = z.re • a.1 + (-z.im) • a.2 := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    change z.re • a.1.val.val p - z.im • a.2.val.val p =
      z.re • a.1.val.val p + (-z.im) • a.2.val.val p
    rw [neg_smul,sub_eq_add_neg]
  have hu : u = (z.re • a.1 + (-z.im) • a.2,z.re • a.2+z.im • a.1) :=
    (hw23ActualHaarBlockRealImag_complex_smul act G free 0 j z t).trans
      (congrArg (fun w => (w,z.re • a.2 + z.im • a.1)) hr)
  change (e u.1,e u.2) = (z.re • e a.1 + (-z.im) • e a.2,z.re • e a.2 + z.im • e a.1)
  apply Prod.ext
  · rw [hu]
    change e (z.re • a.1 + (-z.im) • a.2) = _
    rw [e.map_add,e.map_smul,e.map_smul]
  · rw [hu]
    change e (z.re • a.2 + z.im • a.1) = _
    rw [e.map_add,e.map_smul,e.map_smul]

#print axioms hw23ActualHaarBlock_complex_smul_mem
#print axioms hw23ActualHaarBlockRealImag_complex_smul
#print axioms hw23ActualHaarBlockComplexifiedPositive_complex_smul
#print axioms hw23ActualHaarBlockComplexifiedZero_complex_smul
end CannasHarness.HW23
