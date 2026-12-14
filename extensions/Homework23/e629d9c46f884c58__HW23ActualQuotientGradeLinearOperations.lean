import CannasHarness.HW23ActualQuotientIntegerRealImagGrade
import CannasHarness.HW23ActualHaarComplexifiedBlockArrow

/-! Genuine exterior d and genuine left wedge by the closed curvature
on the actual quotient, as linear arrows of its homogeneous coefficient
modules, together with their componentwise complexifications. -/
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

/-- The proved projection comparison shows linearity of the actual base d. -/
def hw23ActualBasePureDLinear
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    hw23ActualBaseHomogeneous act free n →ₗ[ℝ] hw23ActualBaseHomogeneous act free (n+1) := by
  let P := hw23ActualBasePullLinear act free n
  let PN := hw23ActualBasePullLinear act free (n+1)
  let d := actualCartanOrdinary M (hw23StockCircle_time_smooth act)
  let d0 : hw23ActualBaseHomogeneous act free n → hw23ActualBaseHomogeneous act free (n+1) :=
    hw23ActualBasePure_d act free
  have eq (b : hw23ActualBaseHomogeneous act free n) : (PN (d0 b)).val = d (P b).val :=
    (hw23ActualBasePure_pull_d act free b).symm
  have hQ : Injective PN := hw23ActualBasePure_pull_injective act free
  refine { toFun := d0, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply hQ
    apply Subtype.ext
    change (PN (d0 (a+b))).val = (PN (d0 a + d0 b)).val
    have ha : (P (a+b)).val = (P a).val + (P b).val := congrArg Subtype.val (P.map_add a b)
    have hb : (PN (d0 a+d0 b)).val = (PN (d0 a)).val + (PN (d0 b)).val :=
      congrArg Subtype.val (PN.map_add (d0 a) (d0 b))
    rw [eq a,eq b] at hb
    rw [eq,ha,d.map_add,hb]
  · intro r b
    apply hQ
    apply Subtype.ext
    change (PN (d0 (r • b))).val = (PN (r • d0 b)).val
    have ha : (P (r • b)).val = r • (P b).val := congrArg Subtype.val (P.map_smul r b)
    have hb : (PN (r • d0 b)).val = r • (PN (d0 b)).val :=
      congrArg Subtype.val (PN.map_smul r (d0 b))
    rw [eq b] at hb
    rw [eq,ha,d.map_smul,hb]

theorem hw23ActualBasePureDLinear_apply
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (b : hw23ActualBaseHomogeneous act free n) :
    hw23ActualBasePureDLinear act free n b = hw23ActualBasePure_d act free b := rfl

def hw23ActualBaseCurvatureLinear
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    hw23ActualBaseHomogeneous act free n →ₗ[ℝ] hw23ActualBaseHomogeneous act free (2+n) := by
  let β := hw23ActualHaarBaseCurvature act G free
  refine { toFun := hw23ActualBasePure_wedge act free β, map_add' := ?_, map_smul' := ?_ }
  · intro a b
    apply Subtype.ext
    funext q
    change β.val q * (a.val q + b.val q) = β.val q * a.val q + β.val q * b.val q
    exact mul_add _ _ _
  · intro r a
    apply Subtype.ext
    funext q
    change β.val q * (r • a.val q) = r • (β.val q * a.val q)
    exact mul_smul_comm _ _ _

theorem hw23ActualBaseCurvatureLinear_apply
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (b : hw23ActualBaseHomogeneous act free n) :
    hw23ActualBaseCurvatureLinear act G free n b =
      hw23ActualBasePure_wedge act free (hw23ActualHaarBaseCurvature act G free) b := rfl

def hw23ActualPairDLinear
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    hw23ActualQuotientPairGrade act free n →ₗ[ℝ] hw23ActualQuotientPairGrade act free ((n+1:ℕ):ℤ) :=
  let a := (hw23ActualQuotientPairGrade_ofNatEquiv act free n).symm
  let b := hw23ActualQuotientPairGrade_ofNatEquiv act free (n+1)
  let d := hw23ActualBasePureDLinear act free n
  b.toLinearMap.comp ((d.prodMap d).comp a.toLinearMap)

def hw23ActualPairCurvatureLinear
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ) :
    hw23ActualQuotientPairGrade act free n →ₗ[ℝ] hw23ActualQuotientPairGrade act free ((2+n:ℕ):ℤ) :=
  let a := (hw23ActualQuotientPairGrade_ofNatEquiv act free n).symm
  let b := hw23ActualQuotientPairGrade_ofNatEquiv act free (2+n)
  let k := hw23ActualBaseCurvatureLinear act G free n
  b.toLinearMap.comp ((k.prodMap k).comp a.toLinearMap)

theorem hw23ActualPairDLinear_real_imag
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (a : hw23ActualBaseHomogeneous act free n × hw23ActualBaseHomogeneous act free n) :
    hw23ActualPairDLinear act free n (hw23ActualQuotientPairGrade_ofNatEquiv act free n a) =
      hw23ActualQuotientPairGrade_ofNatEquiv act free (n+1)
        (hw23ActualBasePure_d act free a.1,hw23ActualBasePure_d act free a.2) := by
  unfold hw23ActualPairDLinear
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

theorem hw23ActualPairCurvatureLinear_real_imag
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) (n : ℕ)
    (a : hw23ActualBaseHomogeneous act free n × hw23ActualBaseHomogeneous act free n) :
    let β := hw23ActualHaarBaseCurvature act G free
    hw23ActualPairCurvatureLinear act G free n (hw23ActualQuotientPairGrade_ofNatEquiv act free n a) =
      hw23ActualQuotientPairGrade_ofNatEquiv act free (2+n)
        (hw23ActualBasePure_wedge act free β a.1,hw23ActualBasePure_wedge act free β a.2) := by
  dsimp only [hw23ActualPairCurvatureLinear]
  simp only [LinearMap.comp_apply,LinearEquiv.coe_coe,LinearEquiv.symm_apply_apply]
  rfl

#print axioms hw23ActualBasePureDLinear_apply
#print axioms hw23ActualBaseCurvatureLinear_apply
#print axioms hw23ActualPairDLinear_real_imag
#print axioms hw23ActualPairCurvatureLinear_real_imag

end CannasHarness.HW23
