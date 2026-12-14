import CannasHarness.HW23ActualQuotientGradeLinearOperations

/-! Exact finite-support column arrows of the true quotient model.
They act on the appropriate *dependent* coefficient submodule at each
integer degree and do not require a total grading on arbitrary sections. -/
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

def hw23ActualPairDAtInteger
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i : ℤ) :
    hw23ActualQuotientPairGrade act free i →ₗ[ℝ] hw23ActualQuotientPairGrade act free (i+1) := by
  by_cases ht : 0 ≤ i
  · let g := hw23ActualQuotientPairGrade act free
    have h : (i.toNat:ℤ)=i := Int.toNat_of_nonneg ht
    have hh : ((i.toNat+1:ℕ):ℤ)=i+1 := by omega
    let e := LinearEquiv.ofEq _ _ (congrArg g h.symm)
    let e' := LinearEquiv.ofEq _ _ (congrArg g hh)
    exact e'.toLinearMap.comp ((hw23ActualPairDLinear act free i.toNat).comp e.toLinearMap)
  · exact 0

def hw23ActualPairCurvatureAtInteger
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (i : ℤ) :
    hw23ActualQuotientPairGrade act free i →ₗ[ℝ] hw23ActualQuotientPairGrade act free (i+2) := by
  by_cases ht : 0 ≤ i
  · let g := hw23ActualQuotientPairGrade act free
    have h : (i.toNat:ℤ)=i := Int.toNat_of_nonneg ht
    have hh : ((2+i.toNat:ℕ):ℤ)=i+2 := by omega
    let e := LinearEquiv.ofEq _ _ (congrArg g h.symm)
    let e' := LinearEquiv.ofEq _ _ (congrArg g hh)
    exact e'.toLinearMap.comp ((hw23ActualPairCurvatureLinear act G free i.toNat).comp e.toLinearMap)
  · exact 0

private def columnMapValue
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) {n m : ℤ}
    (L : ∀ j : ℕ, hw23ActualQuotientPairGrade act free (n-2*(j:ℤ)) →ₗ[ℝ]
      hw23ActualQuotientPairGrade act free (m-2*(j:ℤ)))
    (a : hw23ActualQuotientSingleColumn act free n) (j : ℕ) : ComplexifiedSections :=
  (L j ⟨a.val j,a.property j⟩).val

private theorem columnMapValue_support
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) {n m : ℤ}
    (L : ∀ j : ℕ, hw23ActualQuotientPairGrade act free (n-2*(j:ℤ)) →ₗ[ℝ]
      hw23ActualQuotientPairGrade act free (m-2*(j:ℤ)))
    (a : hw23ActualQuotientSingleColumn act free n) (j : ℕ) :
    columnMapValue act free L a j ≠ 0 → j ∈ a.val.support := by
  intro h
  apply Finsupp.mem_support_iff.mpr
  intro h0
  have he : (⟨a.val j,a.property j⟩ :
    hw23ActualQuotientPairGrade act free (n-2*(j:ℤ))) = 0 := Subtype.ext h0
  apply h
  unfold columnMapValue
  rw [he,map_zero]
  rfl

def hw23ActualGradeColumnMap
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) {n m : ℤ}
    (L : ∀ j : ℕ, hw23ActualQuotientPairGrade act free (n-2*(j:ℤ)) →ₗ[ℝ]
      hw23ActualQuotientPairGrade act free (m-2*(j:ℤ))) :
    hw23ActualQuotientSingleColumn act free n →ₗ[ℝ] hw23ActualQuotientSingleColumn act free m where
  toFun a := ⟨Finsupp.onFinset a.val.support (columnMapValue act free L a)
    (columnMapValue_support act free L a),fun j => by
      rw [Finsupp.onFinset_apply]
      exact (L j ⟨a.val j,a.property j⟩).property⟩
  map_add' a b := by
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    simp only [Finsupp.onFinset_apply]
    exact congrArg Subtype.val ((L j).map_add ⟨a.val j,a.property j⟩ ⟨b.val j,b.property j⟩)
  map_smul' r a := by
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    simp only [Finsupp.onFinset_apply]
    exact congrArg Subtype.val ((L j).map_smul r ⟨a.val j,a.property j⟩)

theorem hw23ActualGradeColumnMap_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) {n m : ℤ}
    (L : ∀ j : ℕ, hw23ActualQuotientPairGrade act free (n-2*(j:ℤ)) →ₗ[ℝ]
      hw23ActualQuotientPairGrade act free (m-2*(j:ℤ)))
    (a : hw23ActualQuotientSingleColumn act free n) (j : ℕ) :
    (hw23ActualGradeColumnMap act free L a).val j = (L j ⟨a.val j,a.property j⟩).val :=
  rfl

def hw23ActualColumnExteriorD
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ) :
    hw23ActualQuotientSingleColumn act free n →ₗ[ℝ] hw23ActualQuotientSingleColumn act free (n+1) :=
  hw23ActualGradeColumnMap act free fun j =>
    let g := hw23ActualQuotientPairGrade act free
    let e := LinearEquiv.ofEq _ _
      (congrArg g (by omega : (n-2*(j:ℤ))+1=(n+1)-2*(j:ℤ)))
    e.toLinearMap.comp (hw23ActualPairDAtInteger act free (n-2*(j:ℤ)))

def hw23ActualColumnCurvature
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ) :
    hw23ActualQuotientSingleColumn act free n →ₗ[ℝ] hw23ActualQuotientSingleColumn act free (n+2) :=
  hw23ActualGradeColumnMap act free fun j =>
    let g := hw23ActualQuotientPairGrade act free
    let e := LinearEquiv.ofEq _ _
      (congrArg g (by omega : (n-2*(j:ℤ))+2=(n+2)-2*(j:ℤ)))
    e.toLinearMap.comp (hw23ActualPairCurvatureAtInteger act G free (n-2*(j:ℤ)))

theorem hw23ActualColumnExteriorD_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ)
    (a : hw23ActualQuotientSingleColumn act free n) (j : ℕ) :
    (hw23ActualColumnExteriorD act free n a).val j =
      (hw23ActualPairDAtInteger act free (n-2*(j:ℤ)) ⟨a.val j,a.property j⟩).val :=
  hw23ActualGradeColumnMap_value act free _ a j

theorem hw23ActualColumnCurvature_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ)
    (a : hw23ActualQuotientSingleColumn act free n) (j : ℕ) :
    (hw23ActualColumnCurvature act G free n a).val j =
      (hw23ActualPairCurvatureAtInteger act G free (n-2*(j:ℤ)) ⟨a.val j,a.property j⟩).val :=
  hw23ActualGradeColumnMap_value act free _ a j

#print axioms hw23ActualGradeColumnMap_value
#print axioms hw23ActualColumnExteriorD_value
#print axioms hw23ActualColumnCurvature_value
end CannasHarness.HW23
