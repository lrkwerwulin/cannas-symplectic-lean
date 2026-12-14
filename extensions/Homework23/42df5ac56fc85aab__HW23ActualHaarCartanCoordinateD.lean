import CannasHarness.HW23ActualHaarCartanCoordinates

/-! The original differential on every exact exponent coordinate, with
the two true Haar frame blocks and the actual β − X transition. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 85000
noncomputable section
open Set Function Topology Manifold ExteriorAlgebra Polynomial
open scoped ContDiff Manifold TensorProduct BigOperators
namespace CannasHarness.HW23
open Smooth Smooth.Ch06RiemannianCoordinates

private theorem rightExponent_mulX_zero (p : ℂ[X]) :
    hw23RightPolynomialExponent 0 (X*p) = 0 := by
  change (X*p).coeff 0 • (X : ℂ[X])^0 = 0
  rw [Polynomial.coeff_X_mul_zero,zero_smul]

private theorem rightExponent_mulX_succ (j : ℕ) (p : ℂ[X]) :
    hw23RightPolynomialExponent (j+1) (X*p) = X * hw23RightPolynomialExponent j p := by
  change (X*p).coeff (j+1) • (X : ℂ[X])^(j+1) = X * (p.coeff j • (X : ℂ[X])^j)
  rw [Polynomial.coeff_X_mul,mul_smul_comm,pow_succ']

variable {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [MulAction Circle M] [ContinuousConstSMul Circle M]
  [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
local notation "SD" => EuclideanSpace ℝ (Fin 1)
local notation "IC" => 𝓘(ℝ,SD)
local notation "IM" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "Forms" => invariantForms IM M
local notation "Cartan" => equivariant IM M

omit [FiniteDimensional ℝ E] [ContinuousConstSMul Circle M] [T2Space M] in
private theorem proj_tmul (j : ℕ) (a : Forms) (p : ℂ[X]) :
    hw23OriginalExponentProj j (a ⊗ₜ[ℝ] p) = a ⊗ₜ[ℝ] hw23RightPolynomialExponent j p := by
  rw [hw23OriginalExponentProj,TensorProduct.map_tmul,LinearMap.id_apply]

omit [ContinuousConstSMul Circle M] [T2Space M] in
theorem hw23OriginalCartanD_exponent_zero
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (t : Cartan) :
    hw23OriginalExponentProj 0 (actualCartanDifferential M h t) =
      ordinaryTimesOne (actualCartanOrdinary M h) (hw23OriginalExponentProj 0 t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | tmul a p =>
    rw [actualCartanDifferential_tmul,map_sub,proj_tmul,proj_tmul,proj_tmul,
      ordinaryTimesOne_tmul,rightExponent_mulX_zero,TensorProduct.tmul_zero]
    exact sub_zero (_ : Cartan)
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add]

omit [ContinuousConstSMul Circle M] [T2Space M] in
theorem hw23OriginalCartanD_exponent_succ
    (h : ContMDiff ((IR).prod IM) IM ∞ (circleTime M)) (t : Cartan) (j : ℕ) :
    hw23OriginalExponentProj (j+1) (actualCartanDifferential M h t) =
      ordinaryTimesOne (actualCartanOrdinary M h) (hw23OriginalExponentProj (j+1) t) -
      insertTimesX (actualCartanContraction M h) (hw23OriginalExponentProj j t) := by
  induction t using TensorProduct.induction_on with
  | zero =>
    simp only [map_zero]
    exact (sub_zero (0 : Cartan)).symm
  | tmul a p =>
    rw [actualCartanDifferential_tmul,map_sub,proj_tmul,proj_tmul,proj_tmul,proj_tmul,
      ordinaryTimesOne_tmul,insertTimesX_tmul,rightExponent_mulX_succ]
  | add x y hx hy =>
    rw [map_add,map_add,hx,hy]
    simp only [map_add]
    abel

theorem hw23ActualHaarCartanD_horizontalCoordinate
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {i : ℕ} (b : HW23ActualBasePure act free i) (j : ℕ) (c : ℂ) :
    actualCartanDifferential M (hw23StockCircle_time_smooth act)
        (hw23ActualHaarBaseMonomial act free b j c) =
      hw23ActualHaarBaseMonomial act free (hw23ActualBasePure_d act free b) j c :=
  hw23ActualHaarCartan_pull_monomial act free b (monomial j c)

theorem hw23ActualHaarCartanD_verticalCoordinate
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {i : ℕ} (b : HW23ActualBasePure act free i) (j : ℕ) (c : ℂ) :
    actualCartanDifferential M (hw23StockCircle_time_smooth act)
        (hw23ActualHaarVerticalMonomial act G free b j c) =
      hw23ActualHaarBaseMonomial act free
          (hw23ActualBasePure_wedge act free (hw23ActualHaarBaseCurvature act G free) b) j c -
      hw23ActualHaarVerticalMonomial act G free (hw23ActualBasePure_d act free b) j c -
      hw23ActualHaarBaseMonomial act free b (j+1) c := by
  have e := hw23ActualHaarCartan_theta_monomial_terms act G free b (monomial j c)
  dsimp only at e
  rw [Polynomial.X_mul_monomial] at e
  exact e

/-- Full output coordinate of any fixed total-degree tensor, not just a
monomial; use zero instead of a fictitious negative polynomial exponent. -/
theorem hw23ActualHaarCartanD_allCoordinates
    (act : ContMDiff ((IC).prod IM) IM ∞ (fun gp : Circle × M => gp.1 • gp.2))
    (G : SmoothRiemannianMetric E M) (free : ∀ (p : M) (g : Circle), g • p = p → g = 1)
    {n : ℕ} (t : totalDegree IM M n) (j : Fin (n+2)) :
    let h := hw23StockCircle_time_smooth act
    let dt : totalDegree IM M (n+1) :=
      ⟨actualCartanDifferential M h t.val,actualCartanDifferential_degree M h t.property⟩
    (hw23ActualHaarOriginalCoordinates act G free (n+1) dt j).val =
      ordinaryTimesOne (actualCartanOrdinary M h) (hw23OriginalExponentProj j.val t.val) -
       (if j.val=0 then 0 else insertTimesX (actualCartanContraction M h)
         (hw23OriginalExponentProj (j.val-1) t.val)) := by
  dsimp only
  rw [hw23ActualHaarOriginalCoordinates_val]
  cases hj : j.val with
  | zero =>
    rw [if_pos rfl,hw23OriginalCartanD_exponent_zero]
    exact (sub_zero (_ : Cartan)).symm
  | succ k =>
    rw [if_neg (Nat.succ_ne_zero k),Nat.succ_sub_one]
    exact hw23OriginalCartanD_exponent_succ (hw23StockCircle_time_smooth act) t.val k

#print axioms hw23OriginalCartanD_exponent_zero
#print axioms hw23OriginalCartanD_exponent_succ
#print axioms hw23ActualHaarCartanD_horizontalCoordinate
#print axioms hw23ActualHaarCartanD_verticalCoordinate
#print axioms hw23ActualHaarCartanD_allCoordinates

end CannasHarness.HW23
