import CannasHarness.HW23ActualQuotientIntegerRealImagGrade

/-! Exactly reindex the geometric quotient coefficient pair using the
original polynomial exponent. An exponent past half the total degree
has zero original block and zero in both quotient columns. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000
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

theorem hw23ActualHaarCoordBlock_high_bot
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n j : ℕ) (h : n < 2*j) :
    hw23ActualHaarCoordBlock act G free n j = ⊥ := by
  apply le_antisymm ?_ bot_le
  apply Submodule.span_le.mpr
  intro u hu
  change (∃ (i : ℕ) (b : HW23ActualBasePure act free i) (c : ℂ), i+2*j=n ∧
    u=hw23ActualHaarBaseMonomial act free b j c) ∨
    (∃ (i : ℕ) (b : HW23ActualBasePure act free i) (c : ℂ), i+1+2*j=n ∧
    u=hw23ActualHaarVerticalMonomial act G free b j c) at hu
  rcases hu with ⟨i,b,c,h',_⟩ | ⟨i,b,c,h',_⟩ <;> omega

def hw23ActualHaarBlockGradedPositive
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) :
    hw23ActualHaarCoordBlock act G free (i+1+2*j) j ≃ₗ[ℝ]
      (hw23ActualQuotientPairGrade act free (((i+1+2*j:ℕ):ℤ)-2*(j:ℤ)) ×
       hw23ActualQuotientPairGrade act free (((i+1+2*j:ℕ):ℤ)-1-2*(j:ℤ))) := by
  let P := hw23ActualQuotientPairGrade act free
  let e := hw23ActualHaarBlockComplexifiedPositive act G free i j
  have ha : ((i+1:ℕ):ℤ) = ((i+1+2*j:ℕ):ℤ)-2*(j:ℤ) := by omega
  have hb : (i:ℤ) = ((i+1+2*j:ℕ):ℤ)-1-2*(j:ℤ) := by omega
  let a := (hw23ActualQuotientPairGrade_ofNatEquiv act free (i+1)).trans
      (LinearEquiv.ofEq _ _ (congrArg P ha))
  let b := (hw23ActualQuotientPairGrade_ofNatEquiv act free i).trans
      (LinearEquiv.ofEq _ _ (congrArg P hb))
  exact e.trans (a.prodCongr b)

theorem hw23ActualHaarBlockGradedPositive_values
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i j : ℕ) (t : hw23ActualHaarCoordBlock act G free (i+1+2*j) j) :
    let c := hw23ActualHaarBlockComplexifiedPositive act G free i j t
    let d := hw23ActualHaarBlockGradedPositive act G free i j t
    d.1.val = (c.1.1.val,c.1.2.val) ∧ d.2.val = (c.2.1.val,c.2.2.val) := ⟨rfl,rfl⟩

def hw23ActualHaarBlockGradedZero
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (j : ℕ) :
    hw23ActualHaarCoordBlock act G free (0+2*j) j ≃ₗ[ℝ]
      (hw23ActualQuotientPairGrade act free (((0+2*j:ℕ):ℤ)-2*(j:ℤ)) ×
       hw23ActualQuotientPairGrade act free (((0+2*j:ℕ):ℤ)-1-2*(j:ℤ))) := by
  let P := hw23ActualQuotientPairGrade act free
  let e := hw23ActualHaarBlockComplexifiedZero act G free j
  have ha : (0:ℤ) = ((0+2*j:ℕ):ℤ)-2*(j:ℤ) := by omega
  have hb : ((0+2*j:ℕ):ℤ)-1-2*(j:ℤ) < 0 := by omega
  let a := (hw23ActualQuotientPairGrade_ofNatEquiv act free 0).trans
    (LinearEquiv.ofEq _ _ (congrArg P ha))
  have hz := hw23ActualQuotientPairGrade_neg act free hb
  rw [hz]
  exact (e.trans a).trans LinearEquiv.prodUnique.symm

def hw23ActualHaarBlockGradedIso
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n j : ℕ) :
    hw23ActualHaarCoordBlock act G free n j ≃ₗ[ℝ]
      (hw23ActualQuotientPairGrade act free ((n:ℤ)-2*(j:ℤ)) ×
       hw23ActualQuotientPairGrade act free ((n:ℤ)-1-2*(j:ℤ))) := by
  by_cases h : 2*j ≤ n
  · let i := n-2*j
    have he : i+2*j=n := Nat.sub_add_cancel h
    let C := fun n => hw23ActualHaarCoordBlock act G free n j
    let A := fun n : ℕ => hw23ActualQuotientPairGrade act free ((n:ℤ)-2*(j:ℤ))
    let B := fun n : ℕ => hw23ActualQuotientPairGrade act free ((n:ℤ)-1-2*(j:ℤ))
    have ec : C n = C (i+2*j) := congrArg C he.symm
    have ea : A (i+2*j) = A n := congrArg A he
    have eb : B (i+2*j) = B n := congrArg B he
    let e (k : ℕ) : C (k+2*j) ≃ₗ[ℝ] (A (k+2*j) × B (k+2*j)) := by
      cases k with
      | zero => exact hw23ActualHaarBlockGradedZero act G free j
      | succ k => exact hw23ActualHaarBlockGradedPositive act G free k j
    exact (LinearEquiv.ofEq _ _ ec).trans
      ((e i).trans ((LinearEquiv.ofEq _ _ ea).prodCongr (LinearEquiv.ofEq _ _ eb)))
  · have hn : n < 2*j := Nat.lt_of_not_ge h
    rw [hw23ActualHaarCoordBlock_high_bot act G free n j hn,
      hw23ActualQuotientPairGrade_neg act free (by omega : (n:ℤ)-2*(j:ℤ)<0),
      hw23ActualQuotientPairGrade_neg act free (by omega : (n:ℤ)-1-2*(j:ℤ)<0)]
    exact LinearEquiv.ofSubsingleton _ _

#print axioms hw23ActualHaarCoordBlock_high_bot
#print axioms hw23ActualHaarBlockGradedPositive_values

end CannasHarness.HW23
