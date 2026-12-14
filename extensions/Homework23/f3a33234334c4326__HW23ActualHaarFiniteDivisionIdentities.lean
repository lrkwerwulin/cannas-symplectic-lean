import CannasHarness.HW23ActualHaarFiniteDivision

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

/-- X−β on the same quotient coefficients, before restricting the
degree. On the genuine split arrow its negative acts on b. -/
def hw23ActualHaarXSubCurvature
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) :
    Poly →ₗ[ℝ] Poly :=
  Finsupp.lmapDomain V ℝ Nat.succ - Finsupp.mapRange.linearMap (hw23ActualHaarCurvatureSections act G free)

theorem hw23ActualHaarXSubCurvature_single
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (j : ℕ) (u : V) :
    hw23ActualHaarXSubCurvature act G free (Finsupp.single j u) =
      Finsupp.single (j+1) u - Finsupp.single j (hw23ActualHaarCurvatureSections act G free u) := by
  simp only [hw23ActualHaarXSubCurvature,LinearMap.sub_apply,Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single,Finsupp.mapRange.linearMap_apply,Finsupp.mapRange_single]

theorem hw23ActualHaarXSubCurvature_division_monomial
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (j : ℕ) (u : V) :
    hw23ActualHaarXSubCurvature act G free (hw23ActualHaarDivisionOnMonomial act G free j u) =
      Finsupp.single j u -
        Finsupp.single 0 ((hw23ActualHaarCurvatureSections act G free ^ j) u) := by
  let K := hw23ActualHaarCurvatureSections act G free
  let L := hw23ActualHaarXSubCurvature act G free
  let U := hw23ActualHaarDivisionOnMonomial act G free
  change L (U j u) = Finsupp.single j u - Finsupp.single 0 ((K^j) u)
  induction j generalizing u with
  | zero => simp only [U,hw23ActualHaarDivisionOnMonomial,LinearMap.zero_apply,
      map_zero,pow_zero,Module.End.one_apply,sub_self]
  | succ j ih =>
    change L (Finsupp.single j u + U j (K u)) =
      Finsupp.single (j+1) u - Finsupp.single 0 ((K^(j+1)) u)
    rw [map_add,ih,hw23ActualHaarXSubCurvature_single]
    rw [pow_succ,Module.End.mul_apply,sub_add_sub_cancel]

theorem hw23ActualHaarDivision_xSubCurvature
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (p : Poly) :
    hw23ActualHaarDivision act G free (hw23ActualHaarXSubCurvature act G free p) = p := by
  let D := hw23ActualHaarDivision act G free
  let L := hw23ActualHaarXSubCurvature act G free
  let K := hw23ActualHaarCurvatureSections act G free
  change D (L p) = p
  induction p using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb]
  | single j u =>
    rw [hw23ActualHaarXSubCurvature_single,map_sub,hw23ActualHaarDivision_single,hw23ActualHaarDivision_single]
    change Finsupp.single j u + hw23ActualHaarDivisionOnMonomial act G free j (K u) -
      hw23ActualHaarDivisionOnMonomial act G free j (K u) = Finsupp.single j u
    exact add_sub_cancel_right _ _

theorem hw23ActualHaarXSubCurvature_division
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (p : Poly) :
    hw23ActualHaarXSubCurvature act G free (hw23ActualHaarDivision act G free p) =
      p - Finsupp.single 0 (Finsupp.lsum ℝ
        (fun j : ℕ => hw23ActualHaarCurvatureSections act G free ^ j) p) := by
  let D := hw23ActualHaarDivision act G free
  let L := hw23ActualHaarXSubCurvature act G free
  let K := hw23ActualHaarCurvatureSections act G free
  let C : Poly →ₗ[ℝ] Poly := (Finsupp.lsingle 0).comp (Finsupp.lsum ℝ fun j : ℕ => K ^ j)
  change L (D p) = p - C p
  induction p using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero,map_zero,sub_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,map_add,add_sub_add_comm]
  | single j u =>
    rw [hw23ActualHaarDivision_single]
    change L (hw23ActualHaarDivisionOnMonomial act G free j u) =
      Finsupp.single j u - Finsupp.single 0 (Finsupp.lsum ℝ (fun k : ℕ => K ^ k) (Finsupp.single j u))
    rw [Finsupp.lsum_single]
    exact hw23ActualHaarXSubCurvature_division_monomial act G free j u

/-- Evaluation at the honest β kills the factor X−β, with both
components evaluated at the same curvature. -/
theorem hw23ActualHaarEval_xSubCurvature
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (p : Poly) :
    Finsupp.lsum ℝ (fun j : ℕ => hw23ActualHaarCurvatureSections act G free ^ j)
      (hw23ActualHaarXSubCurvature act G free p) = 0 := by
  let L := hw23ActualHaarXSubCurvature act G free
  let K := hw23ActualHaarCurvatureSections act G free
  let E0 : Poly →ₗ[ℝ] V := Finsupp.lsum ℝ fun j : ℕ => K^j
  change E0 (L p) = 0
  induction p using Finsupp.induction_linear with
  | zero => rw [map_zero,map_zero]
  | add a b ha hb => rw [map_add,map_add,ha,hb,zero_add]
  | single j u =>
    rw [hw23ActualHaarXSubCurvature_single,map_sub]
    change Finsupp.lsum ℝ (fun k : ℕ => K^k) (Finsupp.single (j+1) u) -
      Finsupp.lsum ℝ (fun k : ℕ => K^k) (Finsupp.single j (K u)) = 0
    rw [Finsupp.lsum_single,Finsupp.lsum_single,pow_succ,Module.End.mul_apply,sub_self]

/-- The polynomial factor is exactly the negative of the genuine
vertical-to-horizontal part of the already frozen split arrow. -/
theorem hw23ActualHaarXSubCurvature_column_value
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    (n : ℤ) (b : hw23ActualQuotientSingleColumn act free n) :
    hw23ActualHaarXSubCurvature act G free b.val =
      (hw23ActualColumnTimesX act free n b).val -
        (hw23ActualColumnCurvature act G free n b).val := by
  let e : ℕ ↪ ℕ := ⟨Nat.succ,fun _ _ h => Nat.succ.inj h⟩
  have hX : (Finsupp.lmapDomain V ℝ Nat.succ) b.val =
      (hw23ActualColumnTimesX act free n b).val := by
    change Finsupp.mapDomain (e : ℕ → ℕ) b.val = _
    exact (Finsupp.embDomain_eq_mapDomain e b.val).symm
  have hK : Finsupp.mapRange.linearMap (hw23ActualHaarCurvatureSections act G free) b.val =
      (hw23ActualColumnCurvature act G free n b).val := by
    apply Finsupp.ext
    intro j
    rw [hw23ActualColumnCurvature_value]
    exact (hw23ActualHaarCurvatureSections_int_value act G free _ ⟨b.val j,b.property j⟩).symm
  exact congrArg₂ (·-·) hX hK

#print axioms hw23ActualHaarXSubCurvature_single
#print axioms hw23ActualHaarXSubCurvature_division_monomial
#print axioms hw23ActualHaarDivision_xSubCurvature
#print axioms hw23ActualHaarXSubCurvature_division
#print axioms hw23ActualHaarEval_xSubCurvature
#print axioms hw23ActualHaarXSubCurvature_column_value
end CannasHarness.HW23
