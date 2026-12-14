import CannasHarness.HW23ActualHaarCurvaturePowers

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

def hw23ActualIntegerDerivativeValue
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i : ℤ) (u : V) : V := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  exact if 0 ≤ i then (nativeExteriorDerivative Q i.toNat u.1,nativeExteriorDerivative Q i.toNat u.2)
    else 0

theorem hw23ActualPairDAtInteger_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i : ℤ) (u : hw23ActualQuotientPairGrade act free i) :
    (hw23ActualPairDAtInteger act free i u).val =
      hw23ActualIntegerDerivativeValue act free i u.val := by
  letI := hw23ActualFreeCircleOrbitChartedSpace act free
  letI := hw23ActualFreeCircleOrbitIsManifold act free
  by_cases hi : 0 ≤ i
  · have h : (i.toNat:ℤ) = i := Int.toNat_of_nonneg hi
    let e := LinearEquiv.ofEq _ _ (congrArg (hw23ActualQuotientPairGrade act free) h.symm)
    let u0 := e u
    let E0 := hw23ActualQuotientPairGrade_ofNatEquiv act free i.toNat
    let w := E0.symm u0
    have hW := hw23ActualQuotientPairGrade_ofNatEquiv_value act free i.toNat w
    rw [show E0 w = u0 from E0.apply_symm_apply u0] at hW
    change u.val = (w.1.val,w.2.val) at hW
    have hd := hw23ActualPairDLinear_real_imag act free i.toNat w
    rw [show E0 w = u0 from E0.apply_symm_apply u0] at hd
    unfold hw23ActualPairDAtInteger hw23ActualIntegerDerivativeValue
    simp only [dif_pos hi, if_pos hi]
    change (hw23ActualPairDLinear act free i.toNat u0).val = _
    exact (congrArg Subtype.val hd).trans
      (congrArg (fun v : V => (nativeExteriorDerivative Q i.toNat v.1,
        nativeExteriorDerivative Q i.toNat v.2)) hW.symm)
  · unfold hw23ActualPairDAtInteger hw23ActualIntegerDerivativeValue
    rw [dif_neg hi,if_neg hi,LinearMap.zero_apply]
    rfl

theorem hw23ActualIntegerDerivativeValue_curvature_commutes
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i : ℤ) (u : hw23ActualQuotientPairGrade act free i) :
    hw23ActualIntegerDerivativeValue act free (i+2)
      (hw23ActualHaarCurvatureSections act G free u.val) =
    hw23ActualHaarCurvatureSections act G free
      (hw23ActualIntegerDerivativeValue act free i u.val) := by
  let K := hw23ActualHaarCurvatureSections act G free
  by_cases hi : 0 ≤ i
  · let e := hw23ActualQuotientPairGrade_ofNatEquiv act free i.toNat
    have hc : (i.toNat:ℤ)=i := Int.toNat_of_nonneg hi
    let ep := LinearEquiv.ofEq _ _ (congrArg (hw23ActualQuotientPairGrade act free) hc.symm)
    let w := e.symm (ep u)
    have hW := hw23ActualQuotientPairGrade_ofNatEquiv_value act free i.toNat w
    rw [show e w = ep u from e.apply_symm_apply (ep u)] at hW
    change u.val = (w.1.val,w.2.val) at hW
    have h₂ : 0 ≤ i+2 := by omega
    have hn : (i+2).toNat = 2+i.toNat := by omega
    rw [hW]
    simp only [hw23ActualIntegerDerivativeValue,if_pos hi,if_pos h₂,hn,hw23ActualHaarCurvatureSections_apply]
    exact Prod.ext (hw23ActualOrbitDeRham_curvature_commute_value act G free w.1)
      (hw23ActualOrbitDeRham_curvature_commute_value act G free w.2)
  · let v : V := u.val
    have hu : v ∈ hw23ActualQuotientPairGrade act free i := u.property
    have hb : v ∈ (⊥ : Submodule ℝ V) :=
      hw23ActualQuotientPairGrade_neg act free (lt_of_not_ge hi) ▸ hu
    have hz : u.val = 0 := (Submodule.mem_bot ℝ).mp hb
    rw [hz,map_zero]
    have h : ∀ i, hw23ActualIntegerDerivativeValue act free i 0 = 0 := fun i =>
      (hw23ActualPairDAtInteger_value act free i 0).symm.trans
        (congrArg Subtype.val ((hw23ActualPairDAtInteger act free i).map_zero))
    rw [h,h,map_zero]

theorem hw23ActualPairDAtInteger_square
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i : ℤ) (u : hw23ActualQuotientPairGrade act free i) :
    hw23ActualPairDAtInteger act free (i+1) (hw23ActualPairDAtInteger act free i u) = 0 := by
  by_cases hi : 0 ≤ i
  · let e := hw23ActualQuotientPairGrade_ofNatEquiv act free i.toNat
    have hc : (i.toNat:ℤ)=i := Int.toNat_of_nonneg hi
    let ep := LinearEquiv.ofEq _ _ (congrArg (hw23ActualQuotientPairGrade act free) hc.symm)
    let w := e.symm (ep u)
    have hW := hw23ActualQuotientPairGrade_ofNatEquiv_value act free i.toNat w
    rw [show e w = ep u from e.apply_symm_apply (ep u)] at hW
    change u.val = (w.1.val,w.2.val) at hW
    have h₁ : 0 ≤ i+1 := by omega
    have hn : (i+1).toNat = i.toNat+1 := by omega
    apply Subtype.ext
    rw [hw23ActualPairDAtInteger_value,hw23ActualPairDAtInteger_value,hW]
    simp only [hw23ActualIntegerDerivativeValue,if_pos hi,if_pos h₁,hn]
    exact Prod.ext (congrArg Subtype.val (hw23ActualOrbitDeRham_square act free w.1))
      (congrArg Subtype.val (hw23ActualOrbitDeRham_square act free w.2))
  · let v : V := u.val
    have hu : v ∈ hw23ActualQuotientPairGrade act free i := u.property
    have hb : v ∈ (⊥ : Submodule ℝ V) :=
      hw23ActualQuotientPairGrade_neg act free (lt_of_not_ge hi) ▸ hu
    have hz : u = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp hb)
    rw [hz,map_zero,map_zero]

#print axioms hw23ActualPairDAtInteger_value
#print axioms hw23ActualIntegerDerivativeValue_curvature_commutes
#print axioms hw23ActualPairDAtInteger_square
end CannasHarness.HW23
