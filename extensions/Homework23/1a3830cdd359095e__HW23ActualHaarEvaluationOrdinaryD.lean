import CannasHarness.HW23ActualHaarDCoefficientSingletons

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

/-- Genuine ordinary quotient d commutes with each actual curvature
power, retaining the integer degree of both the input and output. -/
theorem hw23ActualIntegerDerivativeValue_power_commutes
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (j : ℕ) (i : ℤ) (u : hw23ActualQuotientPairGrade act free i) :
    let K := hw23ActualHaarCurvatureSections act G free
    hw23ActualIntegerDerivativeValue act free (i+2*(j:ℤ)) ((K^j) u.val) =
      (K^j) (hw23ActualIntegerDerivativeValue act free i u.val) := by
  dsimp only
  let K := hw23ActualHaarCurvatureSections act G free
  change hw23ActualIntegerDerivativeValue act free (i+2*(j:ℤ)) ((K^j) u.val) =
    (K^j) (hw23ActualIntegerDerivativeValue act free i u.val)
  induction j with
  | zero => simp only [pow_zero,Module.End.one_apply,Int.natCast_zero,mul_zero,add_zero]
  | succ j ih =>
    let w : hw23ActualQuotientPairGrade act free (i+2*(j:ℤ)) :=
      ⟨(K^j) u.val, hw23ActualHaarCurvatureSections_power_grade act G free j i u.property⟩
    have h : i+2*((j+1:ℕ):ℤ) = (i+2*(j:ℤ))+2 := by omega
    rw [pow_succ',Module.End.mul_apply,Module.End.mul_apply,h]
    exact (hw23ActualIntegerDerivativeValue_curvature_commutes act G free _ w).trans (congrArg K ih)

theorem hw23ActualHaarEvalColumn_d_commutes
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (a : hw23ActualQuotientSingleColumn act free n) :
    hw23ActualHaarEvalColumn act G free (n+1) (hw23ActualColumnExteriorD act free n a) =
      hw23ActualPairDAtInteger act free n (hw23ActualHaarEvalColumn act G free n a) := by
  let ex := hw23ActualColumnExteriorD act free n
  let e := hw23ActualHaarEvalColumn act G free n
  let e' := hw23ActualHaarEvalColumn act G free (n+1)
  let d := hw23ActualPairDAtInteger act free n
  let K := hw23ActualHaarCurvatureSections act G free
  let C := hw23ActualQuotientSingleColumn act free
  let P := hw23ActualQuotientPairGrade act free
  let eD : C n →ₗ[ℝ] P (n+1) := e'.comp ex
  let De : C n →ₗ[ℝ] P (n+1) := d.comp e
  have hSingle (j : ℕ) (u : P (n-2*(j:ℤ))) :
      eD (hw23ActualQuotientTypedSingle act free n j u) =
         De (hw23ActualQuotientTypedSingle act free n j u) := by
    let s := hw23ActualQuotientTypedSingle act free n j u
    apply Subtype.ext
    change Finsupp.lsum ℝ (fun k : ℕ => K^k) (ex s).val = (d (e s)).val
    rw [hw23ActualQuotientColumnD_single_value,Finsupp.lsum_single,
      hw23ActualPairDAtInteger_value]
    have hv : (e s).val = (K^j) u.val := Finsupp.lsum_single ℝ _ _ _
    rw [hv]
    have h := (hw23ActualIntegerDerivativeValue_power_commutes act G free j (n-2*(j:ℤ)) u).symm
    simpa only [sub_add_cancel] using h
  change eD a = De a
  let S := ∑ j ∈ a.val.support, hw23ActualQuotientTypedSingle act free n j ⟨a.val j,a.property j⟩
  have hs : S = a := hw23ActualQuotientTypedSingle_sum act free n a
  have hm : eD S = De S := by
    dsimp only [S]
    rw [map_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => hSingle _ _
  exact (congrArg eD hs).symm.trans (hm.trans (congrArg De hs))

#print axioms hw23ActualIntegerDerivativeValue_power_commutes
#print axioms hw23ActualHaarEvalColumn_d_commutes
end CannasHarness.HW23
