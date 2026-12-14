import CannasHarness.HW23ActualHaarComplexifiedOrbitBlocks
import Mathlib.Data.Finsupp.Defs
import Mathlib.Algebra.Module.Submodule.Equiv

/-! Integer grades on real/imaginary pairs of genuine smooth forms of
the literal orbit quotient. A negative degree is zero. The two finitely
supported columns use integer degree n - 2j and n - 1 - 2j. -/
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
local notation "Q" => Quotient (MulAction.orbitRel Circle M)
local notation "B" => EuclideanSpace ℝ (Fin (Module.finrank ℝ E - 1))
local notation "RealSections" => (Q → EA (Module.Dual ℝ B))
local notation "ComplexifiedSections" => (RealSections × RealSections)
local notation "Columns" => ((ℕ →₀ ComplexifiedSections) × (ℕ →₀ ComplexifiedSections))

def hw23ActualQuotientPairGrade
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i : ℤ) :
    Submodule ℝ ComplexifiedSections :=
  if 0 ≤ i then (hw23ActualBaseHomogeneous act free i.toNat).prod
    (hw23ActualBaseHomogeneous act free i.toNat) else ⊥

theorem hw23ActualQuotientPairGrade_nat
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i : ℕ) :
    hw23ActualQuotientPairGrade act free i =
      (hw23ActualBaseHomogeneous act free i).prod (hw23ActualBaseHomogeneous act free i) := by
  simp only [hw23ActualQuotientPairGrade,Int.natCast_nonneg,if_true,Int.toNat_natCast]

theorem hw23ActualQuotientPairGrade_neg
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) {i : ℤ} (hi : i < 0) :
    hw23ActualQuotientPairGrade act free i = ⊥ :=
  if_neg (not_le.mpr hi)

def hw23ActualQuotientPairGrade_ofNatEquiv
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i : ℕ) :
    (hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) ≃ₗ[ℝ]
      hw23ActualQuotientPairGrade act free i := by
  let p := hw23ActualBaseHomogeneous act free i
  let e : (p × p) ≃ₗ[ℝ] p.prod p :=
    { toFun := fun u => ⟨(u.1.val,u.2.val),u.1.property,u.2.property⟩
      invFun := fun u => (⟨u.val.1,u.property.1⟩,⟨u.val.2,u.property.2⟩)
      left_inv := by rintro ⟨⟨_,_⟩,⟨_,_⟩⟩; rfl
      right_inv := by rintro ⟨⟨_,_⟩,_,_⟩; rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact e.trans (LinearEquiv.ofEq _ _ (hw23ActualQuotientPairGrade_nat act free i).symm)

theorem hw23ActualQuotientPairGrade_ofNatEquiv_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i : ℕ)
    (b : hw23ActualBaseHomogeneous act free i × hw23ActualBaseHomogeneous act free i) :
    (hw23ActualQuotientPairGrade_ofNatEquiv act free i b).val = (b.1.val,b.2.val) := rfl

def hw23ActualQuotientSingleColumn
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ) :
    Submodule ℝ (ℕ →₀ ComplexifiedSections) where
  carrier := {a | ∀ j : ℕ, a j ∈ hw23ActualQuotientPairGrade act free (n-2*(j:ℤ))}
  zero_mem' := fun _ => Submodule.zero_mem _
  add_mem' := fun ha hb j => Submodule.add_mem _ (ha j) (hb j)
  smul_mem' := fun r _ ha j => Submodule.smul_mem _ r (ha j)

def hw23ActualQuotientSplitGrade
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ) :
    Submodule ℝ Columns :=
  (hw23ActualQuotientSingleColumn act free n).prod (hw23ActualQuotientSingleColumn act free (n-1))

theorem hw23ActualQuotientSplitGrade_coefficients
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ) (c : Columns) :
    c ∈ hw23ActualQuotientSplitGrade act free n ↔
      (∀ j : ℕ, c.1 j ∈ hw23ActualQuotientPairGrade act free (n-2*(j:ℤ))) ∧
      (∀ j : ℕ, c.2 j ∈ hw23ActualQuotientPairGrade act free (n-1-2*(j:ℤ))) := Iff.rfl

theorem hw23ActualQuotientColumn_vanish
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ)
    (a : hw23ActualQuotientSingleColumn act free n) (j : ℕ) (h : n < 2*(j:ℤ)) :
    a.val j = 0 := by
  have hp : a.val j ∈ hw23ActualQuotientPairGrade act free (n-2*(j:ℤ)) := a.property j
  rw [hw23ActualQuotientPairGrade_neg act free (by omega : n-2*(j:ℤ)<0)] at hp
  exact (Submodule.mem_bot ℝ).mp hp

#print axioms hw23ActualQuotientPairGrade_nat
#print axioms hw23ActualQuotientPairGrade_neg
#print axioms hw23ActualQuotientPairGrade_ofNatEquiv_value
#print axioms hw23ActualQuotientSplitGrade_coefficients
#print axioms hw23ActualQuotientColumn_vanish

end CannasHarness.HW23
