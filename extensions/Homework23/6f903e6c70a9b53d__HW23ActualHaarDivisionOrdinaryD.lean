import CannasHarness.HW23ActualHaarEvaluationOrdinaryD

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

theorem hw23ActualHaarDivision_monomial_coeff
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (j k : ℕ) (u : V) :
    let K := hw23ActualHaarCurvatureSections act G free
    hw23ActualHaarDivisionOnMonomial act G free j u k =
      if k < j then (K^(j-1-k)) u else 0 := by
  dsimp only
  let K := hw23ActualHaarCurvatureSections act G free
  let F := hw23ActualHaarDivisionOnMonomial act G free
  change F j u k = if k < j then (K^(j-1-k)) u else 0
  induction j generalizing u with
  | zero => simp only [F,hw23ActualHaarDivisionOnMonomial,LinearMap.zero_apply,
      Finsupp.zero_apply,Nat.not_lt_zero,if_false]
  | succ j ih =>
    change (Finsupp.single j u + F j (K u)) k = _
    rw [Finsupp.add_apply,ih]
    rcases lt_trichotomy k j with h | h | h
    · have he : j+1-1-k = (j-1-k)+1 := by omega
      have hh : k < j+1 := by omega
      rw [Finsupp.single_eq_of_ne h.ne, zero_add, if_pos h,if_pos hh,he,pow_succ,Module.End.mul_apply]
    · subst k
      have hh : j+1-1-j = 0 := by omega
      rw [Finsupp.single_eq_same,if_neg (lt_irrefl j),add_zero,if_pos (Nat.lt_succ_self j),
        hh,pow_zero,Module.End.one_apply]
    · rw [Finsupp.single_eq_of_ne h.ne.symm,if_neg (by omega : ¬k<j),
        if_neg (by omega : ¬k<j+1),zero_add]

theorem hw23ActualHaarDivisionColumn_d_commutes_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (a : hw23ActualQuotientSingleColumn act free n) :
    (hw23ActualHaarDivisionGraded act G free (n+1) (hw23ActualColumnExteriorD act free n a)).val =
      (hw23ActualColumnExteriorD act free (n-2) (hw23ActualHaarDivisionGraded act G free n a)).val := by
  let C := hw23ActualQuotientSingleColumn act free
  let P := hw23ActualQuotientPairGrade act free
  let K := hw23ActualHaarCurvatureSections act G free
  let Q0 := hw23ActualHaarDivisionGraded act G free
  let d := hw23ActualColumnExteriorD act free
  let F : C n →ₗ[ℝ] (ℕ →₀ V) := (C (n+1-2)).subtype.comp ((Q0 (n+1)).comp (d n))
  let L : C n →ₗ[ℝ] (ℕ →₀ V) := (C (n-2+1)).subtype.comp ((d (n-2)).comp (Q0 n))
  have hSingle (j : ℕ) (u : P (n-2*(j:ℤ))) :
      F (hw23ActualQuotientTypedSingle act free n j u) =
        L (hw23ActualQuotientTypedSingle act free n j u) := by
    let s := hw23ActualQuotientTypedSingle act free n j u
    apply Finsupp.ext
    intro k
    change (Q0 (n+1) (d n s)).val k = (d (n-2) (Q0 n s)).val k
    rw [hw23ActualHaarDivisionGraded_value,hw23ActualQuotientColumnD_single_value,
      hw23ActualHaarDivision_single,hw23ActualColumnExteriorD_value,hw23ActualPairDAtInteger_value]
    have hq : (Q0 n s).val = hw23ActualHaarDivisionOnMonomial act G free j u.val :=
      (hw23ActualHaarDivisionGraded_value act G free n s).trans (hw23ActualHaarDivision_single act G free j u.val)
    have hqk := congrArg (fun w : ℕ →₀ V => w k) hq
    change (Q0 n s).val k = _ at hqk
    change hw23ActualHaarDivisionOnMonomial act G free j
      (hw23ActualIntegerDerivativeValue act free (n-2*(j:ℤ)) u.val) k =
      hw23ActualIntegerDerivativeValue act free (n-2-2*(k:ℤ)) ((Q0 n s).val k)
    rw [hqk,hw23ActualHaarDivision_monomial_coeff,hw23ActualHaarDivision_monomial_coeff]
    by_cases ht : k < j
    · rw [if_pos ht,if_pos ht]
      have h := (hw23ActualIntegerDerivativeValue_power_commutes act G free (j-1-k) (n-2*(j:ℤ)) u).symm
      have he : n-2*(j:ℤ)+2*((j-1-k:ℕ):ℤ) = n-2-2*(k:ℤ) := by omega
      simpa only [he] using h
    · rw [if_neg ht,if_neg ht]
      exact ((hw23ActualPairDAtInteger_value act free _ 0).symm.trans
        (congrArg Subtype.val ((hw23ActualPairDAtInteger act free _).map_zero))).symm
  change F a = L a
  let S := ∑ j ∈ a.val.support, hw23ActualQuotientTypedSingle act free n j ⟨a.val j,a.property j⟩
  have hs : S = a := hw23ActualQuotientTypedSingle_sum act free n a
  have hS : F S = L S := by
    dsimp only [S]
    rw [map_sum,map_sum]
    exact Finset.sum_congr rfl fun j _ => hSingle _ _
  exact (congrArg F hs).symm.trans (hS.trans (congrArg L hs))

#print axioms hw23ActualHaarDivision_monomial_coeff
#print axioms hw23ActualHaarDivisionColumn_d_commutes_value
end CannasHarness.HW23
