import CannasHarness.HW23ActualHaarCurvaturePowers
import CannasHarness.HW23ActualQuotientFinitePairArrow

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

/-- Finite evaluation of the horizontal polynomial at the genuine
Haar curvature, using the exact indexed forms of the quotient. -/
def hw23ActualHaarEvalColumn
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) :
    hw23ActualQuotientSingleColumn act free n →ₗ[ℝ] hw23ActualQuotientPairGrade act free n := by
  let A := hw23ActualQuotientSingleColumn act free n
  let P := hw23ActualQuotientPairGrade act free n
  let K := hw23ActualHaarCurvatureSections act G free
  let f : A →ₗ[ℝ] V := (Finsupp.lsum ℝ fun j : ℕ => K^j).comp A.subtype
  refine f.codRestrict P ?_
  intro a
  change Finsupp.lsum ℝ (fun j : ℕ => K^j) a.val ∈ P
  rw [Finsupp.lsum_apply]
  apply Submodule.sum_mem
  intro j _
  have hj := hw23ActualHaarCurvatureSections_power_grade act G free j (n-2*(j:ℤ)) (a.property j)
  change (K^j) (a.val j) ∈ hw23ActualQuotientPairGrade act free n
  simpa only [sub_add_cancel] using hj

theorem hw23ActualHaarEvalColumn_sum
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (a : hw23ActualQuotientSingleColumn act free n) :
    (hw23ActualHaarEvalColumn act G free n a).val =
      a.val.sum (fun j b => (hw23ActualHaarCurvatureSections act G free ^ j) b) :=
  Finsupp.lsum_apply ℝ _ a.val

theorem hw23ActualHaarEvalColumn_actual_wedge_powers
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (a : hw23ActualQuotientSingleColumn act free n) :
    let β := (hw23ActualHaarBaseCurvature act G free).val
    (hw23ActualHaarEvalColumn act G free n a).val =
      a.val.sum (fun j b => (β^j*b.1, β^j*b.2)) := by
  dsimp only
  rw [hw23ActualHaarEvalColumn_sum]
  exact Finset.sum_congr rfl (fun j _ => hw23ActualHaarCurvatureSections_power_values act G free j _)

/-- Include ordinary quotient forms as the constant horizontal term
and take the vertical column to be zero. -/
def hw23ActualHaarOrdinaryIncl
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ) :
    hw23ActualQuotientPairGrade act free n →ₗ[ℝ] hw23ActualQuotientSplitGrade act free n := by
  refine
    { toFun := fun u => ⟨(Finsupp.single 0 u.val,0),?_,Submodule.zero_mem _⟩
      map_add' := ?_, map_smul' := ?_ }
  · intro j
    by_cases h : j = 0
    · subst j
      simpa only [Finsupp.single_eq_same,Int.natCast_zero,mul_zero,sub_zero] using u.property
    · rw [Finsupp.single_eq_of_ne h]
      exact Submodule.zero_mem _
  · intro a b
    apply Subtype.ext
    exact Prod.ext (Finsupp.single_add _ _ _) (zero_add 0).symm
  · intro r a
    apply Subtype.ext
    exact Prod.ext (Finsupp.smul_single _ _ _).symm (smul_zero _).symm

theorem hw23ActualHaarOrdinaryIncl_values
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℤ)
    (u : hw23ActualQuotientPairGrade act free n) :
    (hw23ActualHaarOrdinaryIncl act free n u).val = (Finsupp.single 0 u.val,0) := rfl

def hw23ActualHaarOrdinaryEval
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) :
    hw23ActualQuotientSplitGrade act free n →ₗ[ℝ] hw23ActualQuotientPairGrade act free n := by
  let f : hw23ActualQuotientSplitGrade act free n →ₗ[ℝ] hw23ActualQuotientSingleColumn act free n :=
    { toFun := fun w => ⟨w.val.1,w.property.1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (hw23ActualHaarEvalColumn act G free n).comp f

theorem hw23ActualHaarOrdinaryEvalIncl
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (u : hw23ActualQuotientPairGrade act free n) :
    hw23ActualHaarOrdinaryEval act G free n (hw23ActualHaarOrdinaryIncl act free n u) = u := by
  apply Subtype.ext
  change Finsupp.lsum ℝ (fun j : ℕ => hw23ActualHaarCurvatureSections act G free ^ j)
    (Finsupp.single 0 u.val) = u.val
  rw [Finsupp.lsum_single, pow_zero, Module.End.one_apply]

#print axioms hw23ActualHaarEvalColumn_sum
#print axioms hw23ActualHaarEvalColumn_actual_wedge_powers
#print axioms hw23ActualHaarOrdinaryIncl_values
#print axioms hw23ActualHaarOrdinaryEvalIncl
end CannasHarness.HW23
