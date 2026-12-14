import CannasHarness.Chapter11HoferNativeFourthVectorIntegrated

/-! Two actual native coordinate Hessians can now be multiplied
with a genuinely varying bounded bilinear coefficient before
taking the L² integral; no pointwise Hessian bound is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16700000
set_option synthInstance.maxHeartbeats 1030000
noncomputable section
open Set Filter Function Metric Manifold MeasureTheory Topology
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedSpace ℝ F] in
theorem native_bishop_CR_two_norm_squares_product_le_fourth (q w : F) :
    (‖q‖*‖w‖)^2≤(‖q‖^4+‖w‖^4)/2 := by
  nlinarith [sq_nonneg (‖q‖^2-‖w‖^2)]

theorem native_bishop_CR_actual_bilinear_jet_L2_bound
    (A : P→F→L[ℝ](F→L[ℝ]F)) (q w : P→F) (p : P) (r D : ℝ)
    (hA : ContinuousOn A (closedBall p r)) (hq : ContinuousOn q (closedBall p r))
    (hw : ContinuousOn w (closedBall p r)) (hD : ∀ z∈closedBall p r,‖A z‖≤D) :
    let F₂ := fun z=>A z (q z) (w z)
    Integrable (fun z=>‖F₂ z‖^2) (Measure.restrict ν (ball p r)) ∧
      nativeBishopCRLocalSquareIntegral F₂ p r≤
        (D^2/2)*(nativeBishopCRVectorFourthIntegral q p r+nativeBishopCRVectorFourthIntegral w p r) := by
  intro F₂
  let V := ball p r
  have hF : ContinuousOn F₂ (closedBall p r) := (hA.clm_apply hq).clm_apply hw
  have hFI : IntegrableOn (fun z=>‖F₂ z‖^2) V ν :=
    ((hF.norm.pow 2).integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hQI : IntegrableOn (fun z=>‖q z‖^4) V ν :=
    ((hq.norm.pow 4).integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hWI : IntegrableOn (fun z=>‖w z‖^4) V ν :=
    ((hw.norm.pow 4).integrableOn_compact (isCompact_closedBall p r)).mono_set ball_subset_closedBall
  have hP (z : P) (hz : z∈V) : ‖F₂ z‖^2≤(D^2/2)*(‖q z‖^4+‖w z‖^4) := by
    have hz' := ball_subset_closedBall hz
    have hM : ‖F₂ z‖≤D*(‖q z‖*‖w z‖) := by
      calc
        _≤‖A z (q z)‖*‖w z‖ := (A z (q z)).le_opNorm _
        _≤(‖A z‖*‖q z‖)*‖w z‖ :=
          mul_le_mul_of_nonneg_right ((A z).le_opNorm _) (norm_nonneg _)
        _≤(D*‖q z‖)*‖w z‖ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hD z hz') (norm_nonneg _)) (norm_nonneg _)
        _=_ := mul_assoc _ _ _
    calc
      _≤(D*(‖q z‖*‖w z‖))^2 := pow_le_pow_left₀ (norm_nonneg _) hM 2
      _=D^2*(‖q z‖*‖w z‖)^2 := mul_pow _ _ _
      _≤D^2*((‖q z‖^4+‖w z‖^4)/2) :=
        mul_le_mul_of_nonneg_left (native_bishop_CR_two_norm_squares_product_le_fourth _ _) (sq_nonneg _)
      _=_ := by ring
  refine ⟨hFI,?_⟩
  unfold nativeBishopCRLocalSquareIntegral nativeBishopCRVectorFourthIntegral
  refine (setIntegral_mono_on hFI ((hQI.add hWI).const_mul (D^2/2)) measurableSet_ball hP).trans_eq ?_
  rw [integral_const_mul]
  change (D^2/2)*(∫ z in V,‖q z‖^4+‖w z‖^4 ∂ν)=_
  rw [integral_add hQI hWI]

#print axioms native_bishop_CR_two_norm_squares_product_le_fourth
#print axioms native_bishop_CR_actual_bilinear_jet_L2_bound
end CannasHarness.Smooth.Ch11HoferNativeBubble
