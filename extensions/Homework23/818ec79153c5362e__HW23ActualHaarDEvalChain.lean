import CannasHarness.HW23ActualHaarDivisionOrdinaryD
import CannasHarness.HW23ActualHaarFiniteDivisionIdentities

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

theorem hw23ActualHaarOrdinaryEval_chain
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (w : hw23ActualQuotientSplitGrade act free n) :
    hw23ActualHaarOrdinaryEval act G free (n+1) (hw23ActualFinitePairArrow act G free n w) =
      hw23ActualPairDAtInteger act free n (hw23ActualHaarOrdinaryEval act G free n w) := by
  let a : hw23ActualQuotientSingleColumn act free n := ⟨w.val.1,w.property.1⟩
  let b : hw23ActualQuotientSingleColumn act free (n-1) := ⟨w.val.2,w.property.2⟩
  let D := hw23ActualFinitePairArrow act G free n
  let E0 : Poly →ₗ[ℝ] V := Finsupp.lsum ℝ (fun j : ℕ => hw23ActualHaarCurvatureSections act G free ^ j)
  let L := hw23ActualHaarXSubCurvature act G free
  let da := hw23ActualColumnExteriorD act free n a
  let kb := hw23ActualColumnCurvature act G free (n-1) b
  let xb := hw23ActualColumnTimesX act free (n-1) b
  apply Subtype.ext
  change E0 (D w).val.1 =
    (hw23ActualPairDAtInteger act free n (hw23ActualHaarEvalColumn act G free n a)).val
  have hv : (D w).val.1 = da.val+kb.val-xb.val :=
    congrArg Prod.fst (hw23ActualFinitePairArrow_values act G free n w)
  have hl : L b.val = xb.val-kb.val := hw23ActualHaarXSubCurvature_column_value act G free (n-1) b
  have hx : da.val+kb.val-xb.val = da.val-L b.val := calc
    da.val+kb.val-xb.val = da.val+(kb.val-xb.val) := add_sub_assoc _ _ _
    _ = da.val+(-L b.val) :=
      congrArg (da.val + ·) ((neg_sub _ _).symm.trans (congrArg Neg.neg hl.symm))
    _ = da.val-L b.val := (sub_eq_add_neg _ _).symm
  rw [hv,hx,map_sub,hw23ActualHaarEval_xSubCurvature,sub_zero]
  exact congrArg Subtype.val (hw23ActualHaarEvalColumn_d_commutes act G free n a)

theorem hw23ActualHaarOrdinaryIncl_chain
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (u : hw23ActualQuotientPairGrade act free n) :
    hw23ActualFinitePairArrow act G free n (hw23ActualHaarOrdinaryIncl act free n u) =
      hw23ActualHaarOrdinaryIncl act free (n+1) (hw23ActualPairDAtInteger act free n u) := by
  let w := hw23ActualHaarOrdinaryIncl act free n u
  let A := hw23ActualQuotientSingleColumn act free
  let a : A n := ⟨w.val.1,w.property.1⟩
  let b : A (n-1) := ⟨w.val.2,w.property.2⟩
  let v : hw23ActualQuotientPairGrade act free (n-2*((0:ℕ):ℤ)) :=
    ⟨u.val,by simpa only [Int.natCast_zero,mul_zero,sub_zero] using u.property⟩
  have ha : a = hw23ActualQuotientTypedSingle act free n 0 v := rfl
  have hb : b = 0 := Subtype.ext rfl
  have hd : (hw23ActualColumnExteriorD act free n a).val =
      Finsupp.single 0 (hw23ActualPairDAtInteger act free n u).val := by
    rw [ha,hw23ActualQuotientColumnD_single_value,hw23ActualPairDAtInteger_value]
    change Finsupp.single 0 (hw23ActualIntegerDerivativeValue act free (n-2*((0:ℕ):ℤ)) u.val) = _
    rw [Int.natCast_zero,mul_zero,sub_zero]
  apply Subtype.ext
  have h := hw23ActualFinitePairArrow_values act G free n w
  change (hw23ActualFinitePairArrow act G free n w).val =
    (Finsupp.single 0 (hw23ActualPairDAtInteger act free n u).val, 0)
  change (hw23ActualFinitePairArrow act G free n w).val =
    ((hw23ActualColumnExteriorD act free n a).val + (hw23ActualColumnCurvature act G free (n-1) b).val -
      (hw23ActualColumnTimesX act free (n-1) b).val,-(hw23ActualColumnExteriorD act free (n-1) b).val) at h
  rw [h,hd,hb,map_zero,map_zero,map_zero]
  exact Prod.ext (by simp) (by simp)

#print axioms hw23ActualHaarOrdinaryEval_chain
#print axioms hw23ActualHaarOrdinaryIncl_chain
end CannasHarness.HW23
