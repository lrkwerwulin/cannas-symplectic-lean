import CannasHarness.HW23ActualQuotientFinsuppColumnOps
import Mathlib.Algebra.Group.Finsupp

/-! The two actual finite columns have their degree-one arrow. The
constant coefficient of X b is zero; exponent j+1 is precisely b_j.
This is the typed quotient-coefficient version of (d a + β b - X b,-d b). -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1950000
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

private def exponentSucc : ℕ ↪ ℕ := ⟨Nat.succ,fun _ _ h => Nat.succ.inj h⟩

private theorem exponentSucc_zero {V : Type} [Zero V] (x : ℕ →₀ V) :
    Finsupp.embDomain exponentSucc x 0 = 0 := by
  apply Finsupp.embDomain_notin_range
  rintro ⟨a,ha⟩
  exact Nat.succ_ne_zero a ha

private theorem exponentSucc_next {V : Type} [Zero V] (x : ℕ →₀ V) (j : ℕ) :
    Finsupp.embDomain exponentSucc x (j+1) = x j :=
  Finsupp.embDomain_apply_self exponentSucc x j

def hw23ActualColumnTimesX
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ) :
    hw23ActualQuotientSingleColumn act free n →ₗ[ℝ] hw23ActualQuotientSingleColumn act free (n+2) where
  toFun x := ⟨Finsupp.embDomain exponentSucc x.val,by
    intro j
    cases j with
    | zero =>
      rw [exponentSucc_zero]
      exact Submodule.zero_mem _
    | succ j =>
      rw [exponentSucc_next]
      have h : n+2-2*((j+1:ℕ):ℤ)=n-2*(j:ℤ) := by omega
      rw [h]
      exact x.property j⟩
  map_add' a b := by
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    cases j with
    | zero =>
      change Finsupp.embDomain exponentSucc (a.val+b.val) 0 =
        Finsupp.embDomain exponentSucc a.val 0 + Finsupp.embDomain exponentSucc b.val 0
      rw [exponentSucc_zero,exponentSucc_zero,exponentSucc_zero,zero_add]
    | succ j =>
      change Finsupp.embDomain exponentSucc (a.val+b.val) (j+1) =
        Finsupp.embDomain exponentSucc a.val (j+1) + Finsupp.embDomain exponentSucc b.val (j+1)
      rw [exponentSucc_next,exponentSucc_next,exponentSucc_next,Finsupp.add_apply]
  map_smul' r a := by
    apply Subtype.ext
    apply Finsupp.ext
    intro j
    cases j with
    | zero =>
      change Finsupp.embDomain exponentSucc (r • a.val) 0 = r • Finsupp.embDomain exponentSucc a.val 0
      rw [exponentSucc_zero,exponentSucc_zero,smul_zero]
    | succ j =>
      change Finsupp.embDomain exponentSucc (r • a.val) (j+1) =
        r • Finsupp.embDomain exponentSucc a.val (j+1)
      rw [exponentSucc_next,exponentSucc_next,Finsupp.smul_apply]

theorem hw23ActualColumnTimesX_zero
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ)
    (b : hw23ActualQuotientSingleColumn act free n) :
    (hw23ActualColumnTimesX act free n b).val 0 = 0 :=
  exponentSucc_zero b.val

theorem hw23ActualColumnTimesX_next
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ)
    (b : hw23ActualQuotientSingleColumn act free n) (j : ℕ) :
    (hw23ActualColumnTimesX act free n b).val (j+1) = b.val j :=
  exponentSucc_next b.val j

def hw23ActualFinitePairArrow
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ) :
    hw23ActualQuotientSplitGrade act free n →ₗ[ℝ] hw23ActualQuotientSplitGrade act free (n+1) := by
  let C := hw23ActualQuotientSingleColumn act free
  let p : hw23ActualQuotientSplitGrade act free n →ₗ[ℝ] C n :=
    { toFun := fun a => ⟨a.val.1,a.property.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q : hw23ActualQuotientSplitGrade act free n →ₗ[ℝ] C (n-1) :=
    { toFun := fun a => ⟨a.val.2,a.property.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let eH := LinearEquiv.ofEq _ _ (congrArg C (by omega : (n-1)+2=n+1))
  let eV := LinearEquiv.ofEq _ _ (congrArg C (by omega : (n-1)+1=(n+1)-1))
  let hD : hw23ActualQuotientSplitGrade act free n →ₗ[ℝ] C (n+1) :=
    (hw23ActualColumnExteriorD act free n).comp p
  let hK : hw23ActualQuotientSplitGrade act free n →ₗ[ℝ] C (n+1) :=
    eH.toLinearMap.comp ((hw23ActualColumnCurvature act G free (n-1)).comp q)
  let hX : hw23ActualQuotientSplitGrade act free n →ₗ[ℝ] C (n+1) :=
    eH.toLinearMap.comp ((hw23ActualColumnTimesX act free (n-1)).comp q)
  let h : hw23ActualQuotientSplitGrade act free n →ₗ[ℝ] C (n+1) := hD+hK+(-1:ℝ) • hX
  let v : hw23ActualQuotientSplitGrade act free n →ₗ[ℝ] C ((n+1)-1) :=
    (-1:ℝ) • (eV.toLinearMap.comp ((hw23ActualColumnExteriorD act free (n-1)).comp q))
  exact
    { toFun := fun a => ⟨((h a).val,(v a).val),(h a).property,(v a).property⟩
      map_add' := fun a b => Subtype.ext (Prod.ext
        (congrArg Subtype.val (h.map_add a b)) (congrArg Subtype.val (v.map_add a b)))
      map_smul' := fun r a => Subtype.ext (Prod.ext
        (congrArg Subtype.val (h.map_smul r a)) (congrArg Subtype.val (v.map_smul r a))) }

theorem hw23ActualFinitePairArrow_values
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ)
    (w : hw23ActualQuotientSplitGrade act free n) :
    let a : hw23ActualQuotientSingleColumn act free n := ⟨w.val.1,w.property.1⟩
    let b : hw23ActualQuotientSingleColumn act free (n-1) := ⟨w.val.2,w.property.2⟩
    (hw23ActualFinitePairArrow act G free n w).val =
      ((hw23ActualColumnExteriorD act free n a).val +
        (hw23ActualColumnCurvature act G free (n-1) b).val -
        (hw23ActualColumnTimesX act free (n-1) b).val,
       -(hw23ActualColumnExteriorD act free (n-1) b).val) := by
  let a : hw23ActualQuotientSingleColumn act free n := ⟨w.val.1,w.property.1⟩
  let b : hw23ActualQuotientSingleColumn act free (n-1) := ⟨w.val.2,w.property.2⟩
  let x := (hw23ActualColumnExteriorD act free n a).val +
    (hw23ActualColumnCurvature act G free (n-1) b).val
  let y := (hw23ActualColumnTimesX act free (n-1) b).val
  let z := (hw23ActualColumnExteriorD act free (n-1) b).val
  change (x + (-1:ℝ) • y,(-1:ℝ) • z) = (x-y,-z)
  apply Prod.ext
  · change x + (-1:ℝ) • y = x-y
    rw [neg_one_smul,sub_eq_add_neg]
  · change (-1:ℝ) • z = -z
    exact neg_one_smul ℝ z

#print axioms hw23ActualColumnTimesX_zero
#print axioms hw23ActualColumnTimesX_next
#print axioms hw23ActualFinitePairArrow_values
end CannasHarness.HW23
