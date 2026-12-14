import CannasHarness.HW23ActualOrbitDeRhamLaws
import Mathlib.LinearAlgebra.Finsupp.LSum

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

/-- Pointwise left wedge by the *same* quotient curvature, on each
of the real and imaginary components. Its domain may also contain
nonsmooth sections; the grade theorem below proves actual preservation. -/
def hw23ActualHaarCurvatureSections
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    Module.End ℝ V where
  toFun w := let β := (hw23ActualHaarBaseCurvature act G free).val; (β * w.1, β * w.2)
  map_add' a b := Prod.ext (mul_add _ _ _) (mul_add _ _ _)
  map_smul' r a := by
    let β := (hw23ActualHaarBaseCurvature act G free).val
    apply Prod.ext
    · funext q
      change β q * (r • a.1 q) = r • (β q * a.1 q)
      exact mul_smul_comm _ _ _
    · funext q
      change β q * (r • a.2 q) = r • (β q * a.2 q)
      exact mul_smul_comm _ _ _

theorem hw23ActualHaarCurvatureSections_apply
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (u : V) :
    let β := (hw23ActualHaarBaseCurvature act G free).val
    hw23ActualHaarCurvatureSections act G free u = (β*u.1, β*u.2) := rfl

theorem hw23ActualHaarCurvatureSections_nat_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i : ℕ) (u : hw23ActualQuotientPairGrade act free i) :
    (hw23ActualPairCurvatureLinear act G free i u).val =
      hw23ActualHaarCurvatureSections act G free u.val := by
  let e := hw23ActualQuotientPairGrade_ofNatEquiv act free i
  have he := hw23ActualPairCurvatureLinear_real_imag act G free i (e.symm u)
  rw [LinearEquiv.apply_symm_apply] at he
  have hv : u.val = ((e.symm u).1.val,(e.symm u).2.val) :=
    (congrArg Subtype.val (e.apply_symm_apply u)).symm.trans
      (hw23ActualQuotientPairGrade_ofNatEquiv_value act free i _)
  exact (congrArg Subtype.val he).trans
    ((congrArg (hw23ActualHaarCurvatureSections act G free) hv).symm)

theorem hw23ActualHaarCurvatureSections_int_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i : ℤ) (u : hw23ActualQuotientPairGrade act free i) :
    (hw23ActualPairCurvatureAtInteger act G free i u).val =
      hw23ActualHaarCurvatureSections act G free u.val := by
  by_cases hi : 0 ≤ i
  · have h : (i.toNat:ℤ) = i := Int.toNat_of_nonneg hi
    let e := LinearEquiv.ofEq _ _ (congrArg (hw23ActualQuotientPairGrade act free) h.symm)
    unfold hw23ActualPairCurvatureAtInteger
    rw [dif_pos hi]
    change (hw23ActualPairCurvatureLinear act G free i.toNat (e u)).val =
      hw23ActualHaarCurvatureSections act G free (e u).val
    exact hw23ActualHaarCurvatureSections_nat_value act G free i.toNat (e u)
  · let v : V := u.val
    have hu : v ∈ hw23ActualQuotientPairGrade act free i := u.property
    have hb : v ∈ (⊥ : Submodule ℝ V) :=
      hw23ActualQuotientPairGrade_neg act free (lt_of_not_ge hi) ▸ hu
    have hz : u.val = 0 := (Submodule.mem_bot ℝ).mp hb
    have he : u = 0 := Subtype.ext hz
    rw [he, map_zero]
    change 0 = hw23ActualHaarCurvatureSections act G free 0
    exact (map_zero _).symm

theorem hw23ActualHaarCurvatureSections_grade
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (i : ℤ) {u : V} (hu : u ∈ hw23ActualQuotientPairGrade act free i) :
    hw23ActualHaarCurvatureSections act G free u ∈ hw23ActualQuotientPairGrade act free (i+2) := by
  rw [←hw23ActualHaarCurvatureSections_int_value act G free i ⟨u,hu⟩]
  exact (hw23ActualPairCurvatureAtInteger act G free i ⟨u,hu⟩).property

theorem hw23ActualHaarCurvatureSections_power_grade
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (j : ℕ) (i : ℤ) {u : V} (hu : u ∈ hw23ActualQuotientPairGrade act free i) :
    (hw23ActualHaarCurvatureSections act G free ^ j) u ∈
      hw23ActualQuotientPairGrade act free (i+2*(j:ℤ)) := by
  induction j with
  | zero => simpa only [pow_zero,Module.End.one_apply,Int.natCast_zero,mul_zero,add_zero]
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply]
    have h := hw23ActualHaarCurvatureSections_grade act G free _ ih
    have he : (i+2*(j:ℤ))+2 = i+2*((j+1:ℕ):ℤ) := by omega
    exact he ▸ h

theorem hw23ActualHaarCurvatureSections_power_values
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (j : ℕ) (u : V) :
    let β := (hw23ActualHaarBaseCurvature act G free).val
    (hw23ActualHaarCurvatureSections act G free ^ j) u = (β^j*u.1, β^j*u.2) := by
  dsimp only
  let β := (hw23ActualHaarBaseCurvature act G free).val
  change _ = (β^j*u.1, β^j*u.2)
  induction j with
  | zero => simp only [pow_zero,Module.End.one_apply,one_mul]
  | succ j ih =>
    rw [pow_succ',Module.End.mul_apply,ih]
    rw [hw23ActualHaarCurvatureSections_apply]
    change (β*(β^j*u.1),β*(β^j*u.2)) = _
    simp only [pow_succ',mul_assoc]

#print axioms hw23ActualHaarCurvatureSections_apply
#print axioms hw23ActualHaarCurvatureSections_nat_value
#print axioms hw23ActualHaarCurvatureSections_int_value
#print axioms hw23ActualHaarCurvatureSections_grade
#print axioms hw23ActualHaarCurvatureSections_power_grade
#print axioms hw23ActualHaarCurvatureSections_power_values
end CannasHarness.HW23
