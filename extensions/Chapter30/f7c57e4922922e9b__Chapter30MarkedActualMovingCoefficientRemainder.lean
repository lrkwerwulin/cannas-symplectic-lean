import CannasHarness.Chapter30MarkedActualHessianRemainder

/-! The whole-clock first-order remainder of the moving operator
coefficient Aₚ: compose the uniform field Hessian remainder with the
first Picard variation, on the same nonlinear paths. This estimate
does not yet differentiate the selected operator P. -/

set_option autoImplicit false
set_option warningAsError true
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 3000
set_option maxHeartbeats 380000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "I" => (Icc (0 : ℝ) 1)
local notation "EndX" => (X →L[ℝ] X)
local notation "VarX" => (X →L[ℝ] EndX)

theorem MarkedSpatialSmallWindow.selected_coefficient_residual_uniform
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ d > 0, ∀ q ∈ Metric.closedBall c (r/2), ‖q-p‖ < d →
      ∀ t ∈ I, ‖markedSelectedVariationalCoefficient F q t -
          markedSelectedVariationalCoefficient F p t -
          markedSelectedCoefficientVariation F p t (q-p)‖ ≤ ε*‖q-p‖ := by
  obtain ⟨M,hM0,hM⟩ := W.selected_field_hessian_bounded hp
  let η := ε/(2*(M+1))
  have hM1 : 0 < M+1 := by linarith only [hM0]
  have hη : 0 < η := div_pos hε (mul_pos (by norm_num) hM1)
  have hηE : η*(M+1) = ε/2 := by
    dsimp only [η]
    field_simp [ne_of_gt hM1]
  have hηM : M*η ≤ ε/2 := by
    calc
      _ = η*M := mul_comm _ _
      _ ≤ η*(M+1) := mul_le_mul_of_nonneg_left (by linarith only) hη.le
      _ = _ := hηE
  obtain ⟨d,hd,hR⟩ := W.coefficient_field_remainder_uniform_at_path hp
    (show 0 < ε/4 by linarith only [hε])
  obtain ⟨d',hd',hP⟩ := W.selected_residual_uniform hp hη
  refine ⟨min (d/2) d',lt_min (half_pos hd) hd',?_⟩
  intro q hq hNear t ht
  let x := markedPicardLimit F p t
  let y := markedPicardLimit F q t
  let u := q-p
  let A := markedSelectedVariationalCoefficient F p t
  let A' := markedSelectedVariationalCoefficient F q t
  let C : VarX := markedSelectedFieldHessian F p t
  let P : EndX := markedSelectedVariationalOperator F p t
  have hL : ‖y-x‖ ≤ (4/3:ℝ)*‖u‖ := W.picard.limit_initial_comparison hq hp ht
  have hρ : ‖u‖ < d/2 := hNear.trans_le (min_le_left _ _)
  have hClose : ‖y-x‖ < d := hL.trans_lt <|
    (mul_lt_mul_of_pos_left hρ (by norm_num : (0:ℝ) < 4/3)).trans (by linarith only [hd])
  have hF : ‖A'-A-C (y-x)‖ ≤ (ε/4)*‖y-x‖ :=
    hR t ht y ((W.picard.limit_path hq).2 ht) hClose
  have hu : ‖u‖ < d' := hNear.trans_le (min_le_right _ _)
  have hT : ‖y-x-P u‖ ≤ η*‖u‖ := hP q hq hu t ht
  have hE : ‖C (y-x-P u)‖ ≤ (ε/2)*‖u‖ := by
    calc
      _ ≤ ‖C‖*‖y-x-P u‖ := C.le_opNorm _
      _ ≤ M*(η*‖u‖) := mul_le_mul (hM t ht) hT (norm_nonneg (y-x-P u)) hM0
      _ = (M*η)*‖u‖ := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hηM (norm_nonneg u)
  have hA : ‖A'-A-C (y-x)‖ ≤ (ε/2)*‖u‖ := by
    calc
      _ ≤ (ε/4)*‖y-x‖ := hF
      _ ≤ (ε/4)*((4/3:ℝ)*‖u‖) := mul_le_mul_of_nonneg_left hL (by positivity)
      _ ≤ _ := by
        have hn := mul_nonneg hε.le (norm_nonneg u)
        nlinarith only [hn]
  have hEq : A'-A-C (P u) = (A'-A-C (y-x)) + C (y-x-P u) := by
    rw [C.map_sub (y-x) (P u)]
    abel
  change ‖A'-A-C (P u)‖ ≤ ε*‖u‖
  rw [hEq]
  calc
    _ ≤ ‖A'-A-C (y-x)‖ + ‖C (y-x-P u)‖ := norm_add_le _ _
    _ ≤ (ε/2)*‖u‖+(ε/2)*‖u‖ := add_le_add hA hE
    _ = _ := by ring

private theorem marked_continuousOn_of_closed_clock_derivative
    {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f v : ℝ → Y} (h : ∀ t ∈ I, HasDerivWithinAt f (v t) I t) :
    ContinuousOn f I := fun t ht => (h t ht).continuousWithinAt

theorem MarkedSpatialSmallWindow.selected_second_operator_time_continuousOn
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) :
    ContinuousOn (markedSelectedSecondVariationalOperator F p) I := by
  let Q : ℝ → VarX := markedSelectedSecondVariationalOperator F p
  let R : ℝ → VarX := fun t => markedSecondVariationLeft
    (markedSelectedVariationalCoefficient F p t) (Q t) + markedSelectedSecondForcing F p t
  exact marked_continuousOn_of_closed_clock_derivative (Y := VarX) (f := Q) (v := R)
    (W.actual_selected_second_operator_curve hp).ode

theorem MarkedSpatialSmallWindow.selected_second_operator_norm_cap
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.closedBall c (r/2)) :
    ∃ M ≥ 0, ∀ t ∈ I, ‖markedSelectedSecondVariationalOperator F p t‖ ≤ M := by
  let Q : ℝ → VarX := markedSelectedSecondVariationalOperator F p
  have hC : ContinuousOn Q I := W.selected_second_operator_time_continuousOn hp
  have hN : ContinuousOn (fun t => ‖Q t‖) I :=
    (continuous_norm (E := VarX)).comp_continuousOn hC
  have h0 : (0:ℝ) ∈ I := by norm_num
  obtain ⟨t,_,hMax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,h0⟩ hN
  exact ⟨‖Q t‖,norm_nonneg (Q t),(isMaxOn_iff.mp hMax)⟩

end Cannas.ActualCoisotropicAffine
