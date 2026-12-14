import CannasHarness.Chapter30MarkedOffmarkSpatialDerivative

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 390000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped Topology ContDiff

local notation "I" => (Icc (0 : ℝ) 1)
local notation "EndR" => (ℝ →L[ℝ] ℝ)

private def A0 (_ : ℝ) : EndR := ContinuousLinearMap.toSpanSingleton ℝ (1/16:ℝ)
private theorem A0Curve : MarkedNativeVariationalCurve A0 := by
  refine marked_native_variational_curve (continuousOn_const) (fun _ _ => ?_)
  norm_num [A0,ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs]

-- The actual operator curve is not merely constant: it has a
-- prescribed nonzero initial direction even at the closed endpoint.
example : HasDerivWithinAt (fun t => markedVariationalOperator A0 t 2) (1/8) I 0 := by
  have hd := A0Curve.eval_ode (2:ℝ) (show (0:ℝ) ∈ I by norm_num)
  rw [A0Curve.initial] at hd
  change HasDerivWithinAt (fun t => markedVariationalOperator A0 t 2) ((2:ℝ)*(1/16)) I 0 at hd
  norm_num at hd
  exact hd

private def quadField (z : ℝ × ℝ) : ℝ := z.1^2/64

private theorem quad_smooth : ContDiff ℝ ∞ quadField := by
  unfold quadField
  fun_prop

private theorem quad_spatial (x t : ℝ) :
    markedSpatialVariation quadField (x,t) = ContinuousLinearMap.toSpanSingleton ℝ (x/32) := by
  have hA := marked_spatial_variation_is_actual isOpen_univ quad_smooth.contDiffOn
    (show (x,t) ∈ (univ : Set (ℝ × ℝ)) from mem_univ _)
  have hd : HasDerivAt (fun y : ℝ => quadField (y,t)) (x/32) x := by
    have h := ((hasDerivAt_id x).fun_pow 2).div_const (64:ℝ)
    exact h.congr_deriv (by simp; ring)
  exact hA.fderiv.symm.trans hd.hasFDerivAt.fderiv

private theorem oneBall_abs {x : ℝ} (hx : x ∈ Metric.closedBall 0 1) : |x| ≤ 1 := by
  simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hx

private theorem quad_picard : MarkedPicardBallWindow quadField univ 0 1 := by
  refine ⟨by norm_num,subset_univ _,quad_smooth.continuous.continuousOn,?_,?_⟩
  · intro q hq _ _
    have hk := oneBall_abs hq
    have hn := abs_le.1 hk
    have hQ : q^2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hn.2) (by linarith only [hn.1] : 0 ≤ q+1)]
    rw [quadField,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    linarith only [hQ]
  · intro t _ q hq w hw
    have hsum : |q+w| ≤ 2 :=
      (abs_add_le q w).trans (by linarith only [oneBall_abs hq,oneBall_abs hw])
    have hEq : q^2/64-w^2/64 = (q-w)*(q+w)/64 := by ring
    change ‖q^2/64-w^2/64‖ ≤ (1/4:ℝ)*‖q-w‖
    rw [hEq,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)]
    nlinarith only [mul_le_mul_of_nonneg_left hsum (abs_nonneg (q-w)),abs_nonneg (q-w)]

private theorem quad_window : MarkedSpatialSmallWindow quadField univ 0 1 := by
  refine ⟨isOpen_univ,quad_smooth.contDiffOn,quad_picard,?_⟩
  intro z hz
  have hB := oneBall_abs hz.1
  rw [quad_spatial,ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<32)]
  linarith only [hB]

private theorem oneQuarter_open : (1/4:ℝ) ∈ Metric.ball 0 (1/2) := by
  norm_num [Metric.mem_ball,Real.dist_eq]

-- A genuine nonlinear field, genuinely nonzero initial point, and
-- unrestricted spatial derivative at the last closed clock.
example : HasFDerivAt (fun q => markedPicardLimit quadField q 1)
    (markedSelectedVariationalOperator quadField (1/4) 1) (1/4) :=
  quad_window.selected_hasFDerivAt oneQuarter_open (by norm_num)

-- Its actual variational trajectory is not the constant identity.
example : HasDerivWithinAt (fun t => markedSelectedVariationalOperator quadField (1/4) t 1)
    (1/128) I 0 := by
  have hB := Metric.ball_subset_closedBall oneQuarter_open
  have H := quad_window.actual_selected_operator_curve hB
  have hInit := (quad_picard.limit_solves_unit hB).1
  have hCoeff : markedSelectedVariationalCoefficient quadField (1/4) 0 =
      ContinuousLinearMap.toSpanSingleton ℝ (1/128:ℝ) := by
    unfold markedSelectedVariationalCoefficient
    rw [hInit,quad_spatial]
    norm_num
  have h := H.eval_ode 1 (show (0:ℝ) ∈ I by norm_num)
  rw [H.initial,hCoeff] at h
  change HasDerivWithinAt (fun t => markedSelectedVariationalOperator quadField (1/4) t 1)
    ((1:ℝ)*(1/128)) I 0 at h
  norm_num at h
  exact h

private abbrev P := ℝ × ℝ
private abbrev Cov := P →L[ℝ] ℝ
private abbrev Two := P [⋀^Fin 2]→L[ℝ] ℝ
private abbrev T := (Unit →* ℝ ≃L[ℝ] ℝ)
private def unitR : T := 1
private theorem unitR_cont : Continuous (fun q : Unit × ℝ => unitR q.1 q.2) :=
  continuous_snd

-- Actual original signed Moser data; the initial point is chosen with
-- nonzero normal coordinate from the true smaller open entry.
example {O : Set P} {B δ : P → Two} {α : P → Cov}
    (h : MarkedActualMoserPencilData unitR unitR O B δ α) {x : ℝ}
    (hx : (x,(0:ℝ)) ∈ O) :
    let F := markedRelativeMoserVector B δ α
    ∃ p : P, p.2 ≠ 0 ∧ HasFDerivAt (fun q => markedPicardLimit F q 1)
      (markedSelectedVariationalOperator F p 1) p := by
  have hFix (g : Unit) : unitR g x = x := rfl
  obtain ⟨_,_,_,hOpen,hOrigin,hD⟩ :=
    exists_actual_marked_offmark_spatial_derivative unitR unitR unitR_cont unitR_cont h hx hFix
  obtain ⟨ε,hε,hSmall⟩ := Metric.isOpen_iff.1 hOpen (x,(0:ℝ)) hOrigin
  let p : P := (x,ε/2)
  have hp : p ∈ Metric.ball (x,(0:ℝ)) ε := by
    rw [Metric.mem_ball]
    change dist (x,ε/2) (x,(0:ℝ)) < ε
    rw [dist_prod_same_left,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  exact ⟨p,(half_pos hε).ne',(hD p (hSmall hp)).2 1 (by norm_num)⟩

#print axioms marked_variational_window
#print axioms marked_native_variational_curve
#print axioms MarkedNativeVariationalCurve.eval_ode
#print axioms marked_spatial_variation_continuousOn
#print axioms marked_spatial_variation_is_actual
#print axioms MarkedSpatialSmallWindow.actual_selected_operator_curve
#print axioms exists_actual_marked_small_variational_window
#print axioms MarkedSpatialSmallWindow.coefficient_uniform_oscillation_at_path
#print axioms MarkedSpatialSmallWindow.spatial_remainder_uniform_at_path
#print axioms MarkedSpatialSmallWindow.selected_residual_uniform
#print axioms MarkedSpatialSmallWindow.selected_hasFDerivWithinAt
#print axioms MarkedSpatialSmallWindow.selected_hasFDerivAt
#print axioms exists_actual_marked_offmark_spatial_derivative
end Cannas.ActualCoisotropicAffine
