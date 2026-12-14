import CannasHarness.HW23ActualOrbitBaseOperations
import CannasHarness.HW23ActualHaarInvariantSplit

/-! The genuine original Cartan differential on the exact Haar
splitting: the honest curvature-minus-indeterminate factor, with
the actual exterior differentiation of the two quotient coefficients. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped ContDiff Manifold TensorProduct
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "Forms" => invariantForms IM M
local notation "Cartan" => equivariant IM M

def hw23ActualCurvatureMinusX
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1) : Cartan :=
  (hw23ActualBasePure_pull act free (hw23ActualHaarBaseCurvature act G free)).val ⊗ₜ[ℝ] (1 : Polynomial ℂ) -
    (1 : Forms) ⊗ₜ[ℝ] (X : Polynomial ℂ)

theorem hw23ActualHaarCartan_pull_monomial
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (b : HW23ActualBasePure act free n) (P : Polynomial ℂ) :
    actualCartanDifferential M (hw23StockCircle_time_smooth act)
        ((hw23ActualBasePure_pull act free b).val ⊗ₜ[ℝ] P) =
      (hw23ActualBasePure_pull act free (hw23ActualBasePure_d act free b)).val ⊗ₜ[ℝ] P := by
  let h := hw23StockCircle_time_smooth act
  let B := hw23ActualBasePure_pull act free b
  have hc : actualCartanContraction M h B.val = 0 :=
    (hw23OriginalHorizontal_iff_actualContraction h B).mp (hw23ActualBasePure_pull_horizontal act free b)
  rw [actualCartanDifferential_tmul,hw23ActualBasePure_pull_d act free b,hc,TensorProduct.zero_tmul]
  exact sub_zero (_ : Cartan)

theorem hw23ActualHaarCartan_theta_monomial_terms
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (b : HW23ActualBasePure act free n) (P : Polynomial ℂ) :
    let θ := (hw23ActualHaarNativeOne act G free).val
    let B := (hw23ActualBasePure_pull act free b).val
    let dB := (hw23ActualBasePure_pull act free (hw23ActualBasePure_d act free b)).val
    let kB := (hw23ActualBasePure_pull act free
      (hw23ActualBasePure_wedge act free (hw23ActualHaarBaseCurvature act G free) b)).val
    actualCartanDifferential M (hw23StockCircle_time_smooth act) ((θ*B) ⊗ₜ[ℝ] P) =
      kB ⊗ₜ[ℝ] P - (θ*dB) ⊗ₜ[ℝ] P - B ⊗ₜ[ℝ] (X*P) := by
  dsimp only
  let h := hw23StockCircle_time_smooth act
  let r := circleRotation_C2_of_nativeTime M h
  let θ := hw23ActualHaarNativeOne act G free
  let B := hw23ActualBasePure_pull act free b
  let c := actualCartanContraction M h
  let d := actualCartanOrdinary M h
  let dB := (hw23ActualBasePure_pull act free (hw23ActualBasePure_d act free b)).val
  let kB := (hw23ActualBasePure_pull act free
      (hw23ActualBasePure_wedge act free (hw23ActualHaarBaseCurvature act G free) b)).val
  have hB : c B.val = 0 :=
    (hw23OriginalHorizontal_iff_actualContraction h B).mp (hw23ActualBasePure_pull_horizontal act free b)
  have hI : c (θ.val*B.val) = B.val := hw23ActualHaarInsert_wedge_basic act G free B.val hB
  have hW := nativeOrdinaryD_super M r θ.property B.property
  change d (θ.val*B.val) = d θ.val * B.val + (-1:ℝ)^1 • (θ.val * d B.val) at hW
  have hT : d θ.val = (hw23ActualBasePure_pull act free (hw23ActualHaarBaseCurvature act G free)).val :=
    (hw23ActualHaarBaseCurvature_pull act G free).symm
  have hder : d B.val = dB := hw23ActualBasePure_pull_d act free b
  have hmul : (hw23ActualBasePure_pull act free (hw23ActualHaarBaseCurvature act G free)).val * B.val =
      kB := (hw23ActualBasePure_pull_wedge act free (hw23ActualHaarBaseCurvature act G free) b).symm
  rw [hT,hder,hmul,pow_one,neg_one_smul,← sub_eq_add_neg] at hW
  change actualCartanDifferential M h ((θ.val*B.val) ⊗ₜ[ℝ] P) =
    kB ⊗ₜ[ℝ] P - (θ.val*dB) ⊗ₜ[ℝ] P - B.val ⊗ₜ[ℝ] (X*P)
  rw [actualCartanDifferential_tmul,hW,hI,TensorProduct.sub_tmul]

theorem hw23ActualHaarCartan_theta_monomial_factor
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (b : HW23ActualBasePure act free n) (P : Polynomial ℂ) :
    let θ := (hw23ActualHaarNativeOne act G free).val
    let B := (hw23ActualBasePure_pull act free b).val
    let dB := (hw23ActualBasePure_pull act free (hw23ActualBasePure_d act free b)).val
    actualCartanDifferential M (hw23StockCircle_time_smooth act) ((θ*B) ⊗ₜ[ℝ] P) =
      hw23ActualCurvatureMinusX act G free * (B ⊗ₜ[ℝ] P) - (θ*dB) ⊗ₜ[ℝ] P := by
  dsimp only
  let B := (hw23ActualBasePure_pull act free b).val
  let K := (hw23ActualBasePure_pull act free (hw23ActualHaarBaseCurvature act G free)).val
  let lhs : Cartan := K ⊗ₜ[ℝ] (1 : Polynomial ℂ)
  let rhs : Cartan := (1 : Forms) ⊗ₜ[ℝ] (X : Polynomial ℂ)
  let z : Cartan := B ⊗ₜ[ℝ] P
  have he : hw23ActualCurvatureMinusX act G free * z =
      (K*B) ⊗ₜ[ℝ] P - B ⊗ₜ[ℝ] (X*P) := by
    change (lhs-rhs)*z = _
    have hm : (lhs-rhs)*z = lhs*z-rhs*z := sub_mul lhs rhs z
    rw [hm]
    dsimp only [lhs,rhs,z]
    simp only [Algebra.TensorProduct.tmul_mul_tmul,one_mul]
  rw [hw23ActualHaarCartan_theta_monomial_terms]
  change _ = hw23ActualCurvatureMinusX act G free * z - _
  rw [he]
  change _ = ((hw23ActualBasePure_pull act free (hw23ActualHaarBaseCurvature act G free)).val *
    (hw23ActualBasePure_pull act free b).val) ⊗ₜ[ℝ] P - _ - _
  rw [← hw23ActualBasePure_pull_wedge act free (hw23ActualHaarBaseCurvature act G free) b]
  abel

theorem hw23ActualHaarCartan_split_monomial
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (a : formDegree IM M Forms (n+1)) (P : Polynomial ℂ) :
    let c := hw23ActualHaarSplitPair act G free a
    let θ := (hw23ActualHaarNativeOne act G free).val
    let dA := (hw23ActualBasePure_pull act free (hw23ActualBasePure_d act free c.1)).val
    let B := (hw23ActualBasePure_pull act free c.2).val
    let dB := (hw23ActualBasePure_pull act free (hw23ActualBasePure_d act free c.2)).val
    actualCartanDifferential M (hw23StockCircle_time_smooth act) (a.val ⊗ₜ[ℝ] P) =
      dA ⊗ₜ[ℝ] P + (hw23ActualCurvatureMinusX act G free * (B ⊗ₜ[ℝ] P) - (θ*dB) ⊗ₜ[ℝ] P) := by
  dsimp only
  let C := hw23ActualHaarSplitPair act G free a
  have hr := hw23ActualHaarSplitPair_reconstruct act G free a
  rw [hr,TensorProduct.add_tmul,map_add,hw23ActualHaarCartan_pull_monomial act free C.1 P,
    hw23ActualHaarCartan_theta_monomial_factor act G free C.2 P]

#print axioms hw23ActualHaarCartan_pull_monomial
#print axioms hw23ActualHaarCartan_theta_monomial_terms
#print axioms hw23ActualHaarCartan_theta_monomial_factor
#print axioms hw23ActualHaarCartan_split_monomial

end CannasHarness.HW23
