import CannasHarness.HW23ActualQuotientGradedExponentIso
import Mathlib.LinearAlgebra.Pi

/-! The actual total-degree Cartan submodule and the two full finitely
supported columns of true quotient form coefficients are linearly
equivalent. No evaluation at curvature or cohomology is used. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped Manifold ContDiff TensorProduct
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

section FixedFiniteRestriction
variable {V : Type} [AddCommGroup V] [Module ℝ V]

private def column (P : ℤ → Submodule ℝ V) (n : ℤ) : Submodule ℝ (ℕ →₀ V) where
  carrier := {a | ∀ j : ℕ, a j ∈ P (n-2*(j:ℤ))}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun ha hb j => Submodule.add_mem _ (ha j) (hb j)
  smul_mem' := fun r _ ha j => Submodule.smul_mem _ r (ha j)

private def extendColumn (P : ℤ → Submodule ℝ V) (n : ℤ) (N : ℕ)
    (f : ∀ j : Fin N, P (n-2*(j.val:ℤ))) : column P n := by
  let v : ℕ → V := fun j => if h : j<N then (f ⟨j,h⟩).val else 0
  refine ⟨Finsupp.onFinset (Finset.range N) v ?_,?_⟩
  · intro j hj
    by_cases h : j<N
    · exact Finset.mem_range.mpr h
    · exact False.elim (hj (dif_neg h))
  · intro j
    rw [Finsupp.onFinset_apply]
    by_cases h : j<N
    · have h' : v j = (f ⟨j,h⟩).val := dif_pos h
      rw [h']
      exact (f ⟨j,h⟩).property
    · have h' : v j = 0 := dif_neg h
      rw [h']
      exact Submodule.zero_mem _

private theorem extendColumn_val (P : ℤ → Submodule ℝ V) (n : ℤ) (N : ℕ)
    (f : ∀ j : Fin N, P (n-2*(j.val:ℤ))) (j : ℕ) :
    (extendColumn P n N f).val j = if h : j<N then (f ⟨j,h⟩).val else 0 := rfl

private theorem column_vanish (P : ℤ → Submodule ℝ V)
    (hneg : ∀ i < 0, P i = ⊥) (n : ℤ) (a : column P n) (j : ℕ) (h : n<2*(j:ℤ)) :
    a.val j = 0 := by
  have ha := a.property j
  rw [hneg _ (by omega)] at ha
  exact (Submodule.mem_bot ℝ).mp ha

private def bothColumns (P : ℤ → Submodule ℝ V) (n : ℤ) : Submodule ℝ ((ℕ →₀ V) × (ℕ →₀ V)) :=
  (column P n).prod (column P (n-1))

private def bothFinite (P : ℤ → Submodule ℝ V) (hneg : ∀ i < 0, P i = ⊥) (n : ℕ) :
    bothColumns P n ≃ₗ[ℝ]
      (∀ j : Fin (n+1), P ((n:ℤ)-2*(j.val:ℤ)) × P ((n:ℤ)-1-2*(j.val:ℤ))) where
  toFun c j := (⟨c.val.1 j.val,c.property.1 j.val⟩,⟨c.val.2 j.val,c.property.2 j.val⟩)
  invFun f :=
    let a := extendColumn P n (n+1) (fun j => (f j).1)
    let b := extendColumn P ((n:ℤ)-1) (n+1) (fun j => (f j).2)
    ⟨(a.val,b.val),a.property,b.property⟩
  left_inv c := by
    apply Subtype.ext
    apply Prod.ext <;> apply Finsupp.ext <;> intro j
    · change (extendColumn P n (n+1) (fun k =>
        ⟨c.val.1 k.val,c.property.1 k.val⟩)).val j = c.val.1 j
      rw [extendColumn_val]
      by_cases h : j<n+1
      · rw [dif_pos h]
      · rw [dif_neg h]
        exact (column_vanish P hneg n ⟨c.val.1,c.property.1⟩ j (by omega)).symm
    · change (extendColumn P ((n:ℤ)-1) (n+1) (fun k =>
        ⟨c.val.2 k.val,c.property.2 k.val⟩)).val j = c.val.2 j
      rw [extendColumn_val]
      by_cases h : j<n+1
      · rw [dif_pos h]
      · rw [dif_neg h]
        exact (column_vanish P hneg ((n:ℤ)-1) ⟨c.val.2,c.property.2⟩ j (by omega)).symm
  right_inv f := by
    funext j
    apply Prod.ext <;> apply Subtype.ext
    · change (extendColumn P n (n+1) (fun k => (f k).1)).val j.val = _
      rw [extendColumn_val,dif_pos j.isLt]
    · change (extendColumn P ((n:ℤ)-1) (n+1) (fun k => (f k).2)).val j.val = _
      rw [extendColumn_val,dif_pos j.isLt]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end FixedFiniteRestriction

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "RealSections" => (Q → EA (Module.Dual ℝ B))
local notation "ComplexifiedSections" => (RealSections × RealSections)

def hw23ActualQuotientColumnsFiniteIso
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    hw23ActualQuotientSplitGrade act free n ≃ₗ[ℝ]
      (∀ j : Fin (n+1),
        hw23ActualQuotientPairGrade act free ((n:ℤ)-2*(j.val:ℤ)) ×
        hw23ActualQuotientPairGrade act free ((n:ℤ)-1-2*(j.val:ℤ))) :=
  bothFinite (hw23ActualQuotientPairGrade act free) (fun _ h => hw23ActualQuotientPairGrade_neg act free h) n

theorem hw23ActualQuotientColumnsFiniteIso_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (c : hw23ActualQuotientSplitGrade act free n) (j : Fin (n+1)) :
    let f := hw23ActualQuotientColumnsFiniteIso act free n c j
    (f.1.val,f.2.val) = (c.val.1 j.val,c.val.2 j.val) := rfl

private def assembleGradedExponents
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    (∀ j : Fin (n+1), hw23ActualHaarCoordBlock act G free n j.val) ≃ₗ[ℝ]
      (∀ j : Fin (n+1),
        hw23ActualQuotientPairGrade act free ((n:ℤ)-2*(j.val:ℤ)) ×
        hw23ActualQuotientPairGrade act free ((n:ℤ)-1-2*(j.val:ℤ))) :=
  LinearEquiv.piCongrRight (R:=ℝ)
    (φ:=fun j : Fin (n+1) => ↥(hw23ActualHaarCoordBlock act G free n j.val))
    (ψ:=fun j : Fin (n+1) =>
      ↥(hw23ActualQuotientPairGrade act free ((n:ℤ)-2*(j.val:ℤ))) ×
      ↥(hw23ActualQuotientPairGrade act free ((n:ℤ)-1-2*(j.val:ℤ))))
    (fun j => hw23ActualHaarBlockGradedIso act G free n j.val)

def hw23ActualHaarTotalToFiniteColumns
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    totalDegree IM M n ≃ₗ[ℝ] hw23ActualQuotientSplitGrade act free n :=
  (hw23ActualHaarOriginalCoordinates act G free n).trans
    ((assembleGradedExponents act G free n).trans
      (hw23ActualQuotientColumnsFiniteIso act free n).symm)

theorem hw23ActualHaarTotalToFiniteColumns_exact_at
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℕ) (t : totalDegree IM M n) (j : Fin (n+1)) :
    let a := hw23ActualHaarTotalToFiniteColumns act G free n t
    let b := hw23ActualHaarBlockGradedIso act G free n j.val
      (hw23ActualHaarOriginalCoordinates act G free n t j)
    (a.val.1 j.val,a.val.2 j.val) = (b.1.val,b.2.val) := by
  let e := hw23ActualQuotientColumnsFiniteIso act free n
  let f := assembleGradedExponents act G free n (hw23ActualHaarOriginalCoordinates act G free n t)
  have h := congrFun (e.apply_symm_apply f) j
  exact congrArg (fun x => (x.1.val,x.2.val)) h

#print axioms hw23ActualQuotientColumnsFiniteIso_value
#print axioms hw23ActualHaarTotalToFiniteColumns_exact_at

end CannasHarness.HW23
