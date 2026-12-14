import CannasHarness.HW23ActualQuotientFinsuppColumnOps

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

/-- Ordinary d on the same actual orbit quotient squares to zero. -/
theorem hw23ActualOrbitDeRham_square
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : hw23ActualBaseHomogeneous act free n) :
    hw23ActualBasePureDLinear act free (n+1) (hw23ActualBasePureDLinear act free n a) = 0 := by
  let p := hw23ActualBasePullLinear act free (n+1+1)
  apply (hw23ActualBasePure_pull_injective act free)
  apply Subtype.ext
  change (p _).val = (p 0).val
  have hz : (p 0).val = 0 := congrArg Subtype.val p.map_zero
  rw [hz]
  change (hw23ActualBasePure_pull act free
    (hw23ActualBasePure_d act free (hw23ActualBasePure_d act free a))).val = 0
  rw [← hw23ActualBasePure_pull_d, ← hw23ActualBasePure_pull_d]
  exact actualCartanOrdinary_square_full M (hw23StockCircle_time_smooth act) _

/-- Multiplication by the actual closed descended curvature commutes
with ordinary d; its degree is even, so the sign is +. -/
theorem hw23ActualOrbitDeRham_curvature_commute_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : hw23ActualBaseHomogeneous act free n) :
    let β := hw23ActualHaarBaseCurvature act G free
    (hw23ActualBasePure_d act free (hw23ActualBasePure_wedge act free β a)).val =
      (hw23ActualBasePure_wedge act free β (hw23ActualBasePure_d act free a)).val := by
  dsimp only
  let β := hw23ActualHaarBaseCurvature act G free
  let θ := hw23ActualHaarNativeOne act G free
  let P {m : ℕ} := @hw23ActualBasePure_pull E M _ _ _ _ _ _ _ _ _ act free m
  let d := actualCartanOrdinary M (hw23StockCircle_time_smooth act)
  let r := circleRotation_C2_of_nativeTime M (hw23StockCircle_time_smooth act)
  have hx : d (P β).val = 0 := by
    change d (hw23ActualBasePure_pull act free β).val = 0
    rw [hw23ActualHaarBaseCurvature_pull]
    exact actualCartanOrdinary_square_full M _ θ.val
  have hh : d ((P β).val * (P a).val) = (P β).val * d (P a).val := by
    have he := nativeOrdinaryD_super M r (P β).property (P a).property
    change d ((P β).val * (P a).val) =
      d (P β).val * (P a).val + (-1:ℝ)^2 • ((P β).val * d (P a).val) at he
    simpa only [hx,zero_mul,zero_add,neg_one_sq,one_smul] using he
  let L := hw23ActualBasePure_d act free (hw23ActualBasePure_wedge act free β a)
  let R := hw23ActualBasePure_wedge act free β (hw23ActualBasePure_d act free a)
  change L.val = R.val
  have hL : (P L).val = d ((P β).val * (P a).val) :=
    (hw23ActualBasePure_pull_d act free _).symm.trans
      (congrArg d (hw23ActualBasePure_pull_wedge act free β a))
  have hR : (P R).val = (P β).val * d (P a).val :=
    (hw23ActualBasePure_pull_wedge act free β _).trans
      (congrArg ((P β).val * ·) (hw23ActualBasePure_pull_d act free a).symm)
  have hv : (P L).val.val = (P R).val.val :=
    congrArg Subtype.val (hL.trans (hh.trans hR.symm))

  let R' : HW23ActualBasePure act free ((2+n)+1) :=
    ⟨R.val,R.property.1,fun q => by simpa only [Nat.add_assoc] using R.property.2 q⟩
  have hVR : (P R').val.val = (P R).val.val := rfl
  have hEq : P L = P R' := Subtype.ext (Subtype.ext (hv.trans hVR.symm))
  exact congrArg Subtype.val (hw23ActualBasePure_pull_injective act free hEq)

#print axioms hw23ActualOrbitDeRham_square
#print axioms hw23ActualOrbitDeRham_curvature_commute_value
end CannasHarness.HW23
