import CannasHarness.HW23ActualHaarOrdinaryEvaluation

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000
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
local notation "IB" => 𝓘(ℝ,B)
local notation "Forms" => invariantForms IM M

local notation "RForms" => (Q → EA (Module.Dual ℝ B))
local notation "V" => (RForms × RForms)
local notation "Poly" => (ℕ →₀ V)

/-- On the j-th monomial, this is the literal quotient
(X^j-β^j)/(X-β) applied to its coefficient. In particular the
degree-zero polynomial contributes zero. -/
def hw23ActualHaarDivisionOnMonomial
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    ℕ → V →ₗ[ℝ] Poly
  | 0 => 0
  | j+1 => Finsupp.lsingle j +
    (hw23ActualHaarDivisionOnMonomial act G free j).comp (hw23ActualHaarCurvatureSections act G free)

def hw23ActualHaarDivision
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    Poly →ₗ[ℝ] Poly := Finsupp.lsum ℝ (hw23ActualHaarDivisionOnMonomial act G free)

theorem hw23ActualHaarDivision_single
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (j : ℕ) (u : V) :
    hw23ActualHaarDivision act G free (Finsupp.single j u) =
      hw23ActualHaarDivisionOnMonomial act G free j u := Finsupp.lsum_single ℝ _ _ _

theorem hw23ActualHaarDivision_monomial_grade
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (j : ℕ) (i : ℤ) {u : V} (hu : u ∈ hw23ActualQuotientPairGrade act free i) :
    hw23ActualHaarDivisionOnMonomial act G free j u ∈
      hw23ActualQuotientSingleColumn act free (i+2*(j:ℤ)-2) := by
  induction j generalizing i u with
  | zero => exact Submodule.zero_mem _
  | succ j ih =>
    let C := hw23ActualQuotientSingleColumn act free
    let K := hw23ActualHaarCurvatureSections act G free
    change Finsupp.single j u + hw23ActualHaarDivisionOnMonomial act G free j (K u) ∈
      C (i+2*((j+1:ℕ):ℤ)-2)
    apply Submodule.add_mem
    · intro k
      by_cases h : k = j
      · subst k
        rw [Finsupp.single_eq_same]
        have he : i = i+2*((j+1:ℕ):ℤ)-2-2*(j:ℤ) := by omega
        simpa only [←he] using hu
      · rw [Finsupp.single_eq_of_ne h]
        exact Submodule.zero_mem _
    · have h := ih (i+2) (hw23ActualHaarCurvatureSections_grade act G free i hu)
      have he : i+2+2*(j:ℤ)-2 = i+2*((j+1:ℕ):ℤ)-2 := by omega
      simpa only [he] using h

/-- The degree loss is exactly two for polynomial division. The final
homotopy puts this result in the vertical column, restoring one degree. -/
def hw23ActualHaarDivisionGraded
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) :
    hw23ActualQuotientSingleColumn act free n →ₗ[ℝ]
      hw23ActualQuotientSingleColumn act free (n-2) := by
  let C := hw23ActualQuotientSingleColumn act free
  let f : C n →ₗ[ℝ] Poly := (hw23ActualHaarDivision act G free).comp (C n).subtype
  refine f.codRestrict (C (n-2)) ?_
  intro a
  change (Finsupp.lsum ℝ (hw23ActualHaarDivisionOnMonomial act G free)) a.val ∈ C (n-2)
  rw [Finsupp.lsum_apply]
  apply Submodule.sum_mem
  intro j _
  have h := hw23ActualHaarDivision_monomial_grade act G free j (n-2*(j:ℤ)) (a.property j)
  have he : n-2*(j:ℤ)+2*(j:ℤ)-2 = n-2 := by omega
  simpa only [he] using h

theorem hw23ActualHaarDivisionGraded_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (a : hw23ActualQuotientSingleColumn act free n) :
    (hw23ActualHaarDivisionGraded act G free n a).val = hw23ActualHaarDivision act G free a.val := rfl

/-- The untransported homotopy for the sign β-X in the actual arrow. -/
def hw23ActualHaarFiniteHomotopy
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) :
    hw23ActualQuotientSplitGrade act free n →ₗ[ℝ] hw23ActualQuotientSplitGrade act free (n-1) := by
  let C := hw23ActualQuotientSingleColumn act free
  let p : hw23ActualQuotientSplitGrade act free n →ₗ[ℝ] C n :=
    { toFun := fun w => ⟨w.val.1,w.property.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let e := LinearEquiv.ofEq _ _ (congrArg C (show n-2=(n-1)-1 by omega))
  let L := (-1:ℝ) • (e.toLinearMap.comp ((hw23ActualHaarDivisionGraded act G free n).comp p))
  exact {
    toFun := fun w => ⟨(0,(L w).val),Submodule.zero_mem _,(L w).property⟩
    map_add' := fun a b => Subtype.ext (Prod.ext (zero_add 0).symm (congrArg Subtype.val (L.map_add a b)))
    map_smul' := fun r a => Subtype.ext (Prod.ext (smul_zero _).symm (congrArg Subtype.val (L.map_smul r a))) }

theorem hw23ActualHaarFiniteHomotopy_values
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (w : hw23ActualQuotientSplitGrade act free n) :
    (hw23ActualHaarFiniteHomotopy act G free n w).val =
      (0,-hw23ActualHaarDivision act G free w.val.1) := by
  change (0,(-1:ℝ) • hw23ActualHaarDivision act G free w.val.1) = _
  exact Prod.ext rfl (neg_one_smul _ _)

#print axioms hw23ActualHaarDivision_single
#print axioms hw23ActualHaarDivision_monomial_grade
#print axioms hw23ActualHaarDivisionGraded_value
#print axioms hw23ActualHaarFiniteHomotopy_values
end CannasHarness.HW23
