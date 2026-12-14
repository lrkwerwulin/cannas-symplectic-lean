import CannasHarness.Chapter11HoferNativeThirdForceOperatorBounds

/-! Square-integral estimates for products of the actual nested
operator slots. Only the one unbounded slot is controlled in L²;
the remaining slots have uniform first-jet bounds. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 19600000
set_option synthInstance.maxHeartbeats 1220000
set_option synthInstance.maxSize 768
noncomputable section
open Set Filter Function Metric Manifold MeasureTheory Topology
open scoped BigOperators ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
local notation "L₁" => F→L[ℝ]F
local notation "L₂" => F→L[ℝ]L₁
local notation "L₃" => F→L[ℝ]L₂
local notation "L₄" => F→L[ℝ]L₃
local instance : NormedAddCommGroup L₁ := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ L₁ := inferInstance
local instance : NormedAddCommGroup L₂ := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ L₂ := inferInstance
local instance : NormedAddCommGroup L₃ := ContinuousLinearMap.toNormedAddCommGroup
local instance : NormedSpace ℝ L₃ := inferInstance
local instance : NormedAddCommGroup L₄ := ContinuousLinearMap.toNormedAddCommGroup

theorem native_bishop_CR_actual_two_slot_L2_mixed
    (B : P→L₂) (q T : P→F) (p : P) (r M G U : ℝ)
    (hB : ContinuousOn B (closedBall p r)) (hq : ContinuousOn q (closedBall p r))
    (hT : ContinuousOn T (closedBall p r))
    (hM : ∀ z∈closedBall p r,‖B z‖≤M) (hG : ∀ z∈closedBall p r,‖q z‖≤G)
    (hU : nativeBishopCRLocalSquareIntegral T p r≤U) :
    nativeBishopCRLocalSquareIntegral (fun z=>B z (q z) (T z)) p r≤(M*G)^2*U ∧
      nativeBishopCRLocalSquareIntegral (fun z=>B z (T z) (q z)) p r≤(M*G)^2*U := by
  constructor
  · refine (native_bishop_CR_actual_square_integral_of_norm_compare _ T p r (M*G)
      ((hB.clm_apply hq).clm_apply hT) hT (fun z hz=>?_)).trans
      (mul_le_mul_of_nonneg_left hU (sq_nonneg _))
    simpa only [mul_assoc] using
      native_bishop_CR_two_slot_cap (B z) (q z) (T z) M G ‖T z‖ (hM z hz) (hG z hz) le_rfl
  · refine (native_bishop_CR_actual_square_integral_of_norm_compare _ T p r (M*G)
      ((hB.clm_apply hT).clm_apply hq) hT (fun z hz=>?_)).trans
      (mul_le_mul_of_nonneg_left hU (sq_nonneg _))
    exact (native_bishop_CR_two_slot_cap (B z) (T z) (q z) M ‖T z‖ G
      (hM z hz) le_rfl (hG z hz)).trans_eq (by ring)

theorem native_bishop_CR_actual_three_slot_L2_mixed
    (C : P→L₃) (q v H : P→F) (p : P) (r M G U : ℝ)
    (hC : ContinuousOn C (closedBall p r)) (hq : ContinuousOn q (closedBall p r))
    (hv : ContinuousOn v (closedBall p r)) (hH : ContinuousOn H (closedBall p r))
    (hM : ∀ z∈closedBall p r,‖C z‖≤M)
    (hG : ∀ z∈closedBall p r,‖q z‖≤G ∧ ‖v z‖≤G)
    (hU : nativeBishopCRLocalSquareIntegral H p r≤U) :
    nativeBishopCRLocalSquareIntegral (fun z=>C z (q z) (v z) (H z)) p r≤(M*G^2)^2*U ∧
    nativeBishopCRLocalSquareIntegral (fun z=>C z (q z) (H z) (v z)) p r≤(M*G^2)^2*U ∧
    nativeBishopCRLocalSquareIntegral (fun z=>C z (H z) (q z) (v z)) p r≤(M*G^2)^2*U := by
  refine ⟨?_,?_,?_⟩
  · refine (native_bishop_CR_actual_square_integral_of_norm_compare _ H p r (M*G^2)
      (((hC.clm_apply hq).clm_apply hv).clm_apply hH) hH (fun z hz=>?_)).trans
      (mul_le_mul_of_nonneg_left hU (sq_nonneg _))
    simpa only [pow_two,mul_assoc] using native_bishop_CR_three_slot_cap (C z) (q z) (v z)
      (H z) M G G ‖H z‖ (hM z hz) (hG z hz).1 (hG z hz).2 le_rfl
  · refine (native_bishop_CR_actual_square_integral_of_norm_compare _ H p r (M*G^2)
      (((hC.clm_apply hq).clm_apply hH).clm_apply hv) hH (fun z hz=>?_)).trans
      (mul_le_mul_of_nonneg_left hU (sq_nonneg _))
    exact (native_bishop_CR_three_slot_cap (C z)
      (q z) (H z) (v z) M G ‖H z‖ G (hM z hz) (hG z hz).1 le_rfl (hG z hz).2).trans_eq (by ring)
  · refine (native_bishop_CR_actual_square_integral_of_norm_compare _ H p r (M*G^2)
      (((hC.clm_apply hH).clm_apply hq).clm_apply hv) hH (fun z hz=>?_)).trans
      (mul_le_mul_of_nonneg_left hU (sq_nonneg _))
    exact (native_bishop_CR_three_slot_cap (C z)
      (H z) (q z) (v z) M ‖H z‖ G G (hM z hz) le_rfl (hG z hz).1 (hG z hz).2).trans_eq (by ring)

theorem native_bishop_CR_actual_four_slot_L2_bounded
    (D : P→L₄) (q v w y : P→F) (p : P) (r M G : ℝ)
    (hD : ContinuousOn D (closedBall p r))
    (hq : ContinuousOn q (closedBall p r)) (hv : ContinuousOn v (closedBall p r))
    (hw : ContinuousOn w (closedBall p r)) (hy : ContinuousOn y (closedBall p r))
    (hM : ∀ z∈closedBall p r,‖D z‖≤M)
    (hG : ∀ z∈closedBall p r,‖q z‖≤G ∧ ‖v z‖≤G ∧ ‖w z‖≤G ∧ ‖y z‖≤G) :
    nativeBishopCRLocalSquareIntegral (fun z=>D z (q z) (v z) (w z) (y z)) p r≤
      (M*G^4)^2*(∫ _ in ball p r,(1:ℝ) ∂ν) := by
  let V := ball p r
  let Q := fun z=>D z (q z) (v z) (w z) (y z)
  let C := (M*G^4)^2
  have hQ : ContinuousOn Q (closedBall p r) :=
    (((hD.clm_apply hq).clm_apply hv).clm_apply hw).clm_apply hy
  have hI : IntegrableOn (fun z=>‖Q z‖^2) V ν :=
    ((hQ.norm.pow 2).integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hC : IntegrableOn (fun _=>C) V ν :=
    (continuousOn_const.integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  refine (setIntegral_mono_on hI hC measurableSet_ball (fun z hz=>?_)).trans_eq ?_
  · have hb := ball_subset_closedBall hz
    obtain ⟨hq',hv',hw',hy'⟩ := hG z hb
    exact pow_le_pow_left₀ (norm_nonneg _)
      (native_bishop_CR_four_slot_cap (D z) (q z) (v z) (w z) (y z) M G (hM z hb) hq' hv' hw' hy') 2
  · rw [←integral_const_mul]
    simp only [mul_one]
    rfl

#print axioms native_bishop_CR_actual_two_slot_L2_mixed
#print axioms native_bishop_CR_actual_three_slot_L2_mixed
#print axioms native_bishop_CR_actual_four_slot_L2_bounded
end CannasHarness.Smooth.Ch11HoferNativeBubble
