import CannasHarness.Chapter11HoferNativeThirdForceSummands
import CannasHarness.Chapter11HoferNativeBishopSecondForceIntegral

/-! Finite L² aggregation on the same true restricted product
measure, by an actual pointwise norm inequality. The term caps
need not be pointwise caps. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19500000
set_option synthInstance.maxHeartbeats 1160000
noncomputable section
open Set Filter Function Metric Manifold MeasureTheory Topology
open scoped BigOperators ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {F ι : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [Fintype ι]

omit [NormedSpace ℝ F] in
theorem native_bishop_CR_norm_sum_square_le_count (q : ι→F) :
    ‖∑ i,q i‖^2≤(Fintype.card ι : ℝ)*∑ i,‖q i‖^2 := by
  calc
    _≤(∑ i,‖q i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ q) 2
    _≤_ := by
      simpa [mul_comm] using Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
        (fun i=>‖q i‖) (fun _=>(1:ℝ))

omit [NormedSpace ℝ F] in
theorem native_bishop_CR_actual_finite_sum_square_integral_budget
    (q : ι→P→F) (p : P) (r : ℝ) (C : ι→ℝ)
    (hq : ∀ i,ContinuousOn (q i) (closedBall p r))
    (hC : ∀ i,nativeBishopCRLocalSquareIntegral (q i) p r≤C i) :
    let s := fun z=>∑ i,q i z
    Integrable (fun z=>‖s z‖^2) (Measure.restrict ν (ball p r)) ∧
      nativeBishopCRLocalSquareIntegral s p r≤(Fintype.card ι : ℝ)*∑ i,C i := by
  intro s
  let V := ball p r
  let A : ι→P→ℝ := fun i z=>‖q i z‖^2
  let m : ℝ := Fintype.card ι
  have hSc : ContinuousOn s (closedBall p r) :=
    continuousOn_finsetSum _ (fun i _=>hq i)
  have hSI : IntegrableOn (fun z=>‖s z‖^2) V ν :=
    ((hSc.norm.pow 2).integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hAI (i : ι) : IntegrableOn (A i) V ν :=
    (((hq i).norm.pow 2).integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hSum : IntegrableOn (fun z=>∑ i,A i z) V ν := integrable_finsetSum _ (fun i _=>hAI i)
  refine ⟨hSI,?_⟩
  change (∫ z in V,‖s z‖^2 ∂ν)≤m*∑ i,C i
  refine (setIntegral_mono_on hSI (hSum.const_mul m) measurableSet_ball
    (fun z _=>native_bishop_CR_norm_sum_square_le_count (fun i=>q i z))).trans ?_
  rw [integral_const_mul]
  have hIs : (∫ z in V,∑ i,A i z ∂ν)=(∑ i,(∫ z in V,A i z ∂ν)) :=
    integral_finsetSum (μ:=Measure.restrict ν V) (Finset.univ : Finset ι)
      (f:=A) (fun i _=>hAI i)
  rw [hIs]
  exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _=>hC i)) (Nat.cast_nonneg _)

omit [NormedSpace ℝ F] [Fintype ι] in
theorem native_bishop_CR_actual_square_integral_of_norm_compare
    (u v : P→F) (p : P) (r D : ℝ)
    (hu : ContinuousOn u (closedBall p r)) (hv : ContinuousOn v (closedBall p r))
    (hD : ∀ z∈closedBall p r,‖u z‖≤D*‖v z‖) :
    nativeBishopCRLocalSquareIntegral u p r≤D^2*nativeBishopCRLocalSquareIntegral v p r := by
  let V := ball p r
  have hUI : IntegrableOn (fun z=>‖u z‖^2) V ν :=
    ((hu.norm.pow 2).integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hVI : IntegrableOn (fun z=>‖v z‖^2) V ν :=
    ((hv.norm.pow 2).integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  unfold nativeBishopCRLocalSquareIntegral
  refine (setIntegral_mono_on hUI (hVI.const_mul (D^2)) measurableSet_ball (fun z hz=>?_)).trans_eq ?_
  · exact (pow_le_pow_left₀ (norm_nonneg _) (hD z (ball_subset_closedBall hz)) 2).trans_eq (mul_pow _ _ _)
  · rw [integral_const_mul]

#print axioms native_bishop_CR_norm_sum_square_le_count
#print axioms native_bishop_CR_actual_finite_sum_square_integral_budget
#print axioms native_bishop_CR_actual_square_integral_of_norm_compare
end CannasHarness.Smooth.Ch11HoferNativeBubble
