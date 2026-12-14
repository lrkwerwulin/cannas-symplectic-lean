import CannasHarness.Chapter30MarkedNativeEndpointDiffeomorph

/-! Every marked starting point in the same window has its actual
constant trajectory and exact identity endpoint jet, not only the
point used to choose the original invariant neighborhood. -/

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 390000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
local notation "EndX" => (X →L[ℝ] X)
local notation "IdX" => (ContinuousLinearMap.id ℝ X)
local notation "I" => (Icc (0 : ℝ) 1)

theorem MarkedSpatialSmallWindow.selected_fixed_of_zero_field
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.ball c (r/2))
    (h0 : ∀ t ∈ I, F (p,t) = 0) :
    ∀ t ∈ I, markedPicardLimit F p t = p := by
  have h : markedUnitCurveSolves F (fun _ => p) := by
    intro t ht
    rw [h0 t ht]
    exact hasDerivWithinAt_const t I p
  exact W.picard.limit_unique_actual hp h rfl

theorem MarkedSpatialSmallWindow.fixed_time_one_first_jet
    {F : X × ℝ → X} {D : Set (X × ℝ)} {c p : X} {r : ℝ}
    (W : MarkedSpatialSmallWindow F D c r) (hp : p ∈ Metric.ball c (r/2))
    (h0 : ∀ t ∈ I, F (p,t) = 0) (hA : ∀ t ∈ I, markedSpatialVariation F (p,t) = 0) :
    markedPicardTimeOne F p = p ∧ HasFDerivAt (markedPicardTimeOne F) IdX p := by
  let A := markedSelectedVariationalCoefficient F p
  let P := markedSelectedVariationalOperator F p
  have hFixed := W.selected_fixed_of_zero_field hp h0
  have hZ (t : ℝ) (ht : t ∈ I) : A t = 0 := by
    change markedSpatialVariation F (markedPicardLimit F p t,t) = 0
    rw [hFixed t ht,hA t ht]
  have H := W.actual_selected_operator_curve (Metric.ball_subset_closedBall hp)
  have hD (t : ℝ) (ht : t ∈ I) : HasDerivWithinAt P (0:EndX) I t := by
    have h : HasDerivWithinAt P ((A t).comp (P t)) I t := H.ode t ht
    rw [hZ t ht,ContinuousLinearMap.zero_comp] at h
    exact h
  have h1 : (1:ℝ) ∈ I := by norm_num
  have hNorm := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hD
    (fun _ _ => by norm_num : ∀ t ∈ I, ‖(0:EndX)‖ ≤ (0:ℝ))
    (convex_Icc 0 1) (by norm_num : (0:ℝ) ∈ I) h1
  have hEq : P 1 = P 0 := by
    have hN : ‖P 1-P 0‖ = 0 :=
      le_antisymm (hNorm.trans_eq (zero_mul _)) (norm_nonneg _)
    exact sub_eq_zero.mp (norm_eq_zero.mp hN)
  have hId : P 1 = IdX := hEq.trans H.initial
  have hF : HasFDerivAt (markedPicardTimeOne F) (P 1) p := W.selected_hasFDerivAt hp h1
  rw [hId] at hF
  exact ⟨hFixed 1 h1,hF⟩

end Cannas.ActualCoisotropicAffine
