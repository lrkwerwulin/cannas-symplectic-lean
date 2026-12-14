import CannasHarness.Chapter30MarkedActualJointC1

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 450000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

local notation "I" => (Icc (0 : ℝ) 1)
local notation "EndR" => (ℝ →L[ℝ] ℝ)

private def A0 (_ : ℝ) : EndR := 0
private def A1 (_ : ℝ) : EndR := ContinuousLinearMap.toSpanSingleton ℝ (1/16:ℝ)

-- Distinct true operator coefficient fields, with exact norm
-- discrepancy 1/16, force a nonvacuous uniform bound over the clock.
example : ∀ t ∈ I, ‖markedVariationalOperator A1 t-markedVariationalOperator A0 t‖ ≤ (5/56:ℝ) := by
  have h1 (t : ℝ) : ‖A1 t‖ ≤ (1/8:ℝ) := by
    norm_num [A1,ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs]
  have HA : MarkedNativeVariationalCurve A0 :=
    marked_native_variational_curve continuousOn_const (fun _ _ => by norm_num [A0])
  have HB : MarkedNativeVariationalCurve A1 :=
    marked_native_variational_curve continuousOn_const (fun t _ => h1 t)
  have hDiff (t : ℝ) (_ : t ∈ I) : ‖A1 t-A0 t‖ ≤ (1/16:ℝ) := by
    norm_num [A1,A0,ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs]
  have h := HA.uniform_operator_comparison HB (fun t _ => h1 t) (by norm_num) hDiff
  simpa only [show (10/7:ℝ)*(1/16:ℝ) = 5/56 by norm_num] using h

private def field (z : ℝ × ℝ) : ℝ := z.1^2/64+z.2/64

private theorem field_smooth : ContDiff ℝ ∞ field := by
  unfold field
  fun_prop

private theorem abs_le_one {q : ℝ} (hq : q ∈ Metric.closedBall 0 1) : |q| ≤ 1 := by
  simpa only [Metric.mem_closedBall,Real.dist_eq,sub_zero] using hq

private theorem field_picard : MarkedPicardBallWindow field univ 0 1 := by
  refine ⟨by norm_num,subset_univ _,field_smooth.continuous.continuousOn,?_,?_⟩
  · intro q hq t ht
    have hn := abs_le.1 (abs_le_one hq)
    have hQ : q^2 ≤ 1 := by
      nlinarith only [mul_nonneg (sub_nonneg.2 hn.2) (by linarith only [hn.1] : 0 ≤ q+1)]
    rw [field,Real.norm_eq_abs,abs_of_nonneg (by positivity [ht.1])]
    linarith only [hQ,ht.2]
  · intro t _ q hq w hw
    have hsum : |q+w| ≤ 2 := (abs_add_le q w).trans (by linarith only [abs_le_one hq,abs_le_one hw])
    have hEq : q^2/64+t/64-(w^2/64+t/64) = (q-w)*(q+w)/64 := by ring
    change ‖q^2/64+t/64-(w^2/64+t/64)‖ ≤ (1/4:ℝ)*‖q-w‖
    rw [hEq,Real.norm_eq_abs,Real.norm_eq_abs,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<64)]
    nlinarith only [mul_le_mul_of_nonneg_left hsum (abs_nonneg (q-w)),abs_nonneg (q-w)]

private theorem field_spatial (x t : ℝ) :
    markedSpatialVariation field (x,t) = ContinuousLinearMap.toSpanSingleton ℝ (x/32) := by
  have hA := marked_spatial_variation_is_actual isOpen_univ field_smooth.contDiffOn
    (show (x,t) ∈ (univ : Set (ℝ × ℝ)) from mem_univ _)
  have hd : HasDerivAt (fun y : ℝ => field (y,t)) (x/32) x := by
    have h := (((hasDerivAt_id x).fun_pow 2).div_const (64:ℝ)).add_const (t/64)
    exact h.congr_deriv (by simp; ring)
  exact hA.fderiv.symm.trans hd.hasFDerivAt.fderiv

private theorem field_window : MarkedSpatialSmallWindow field univ 0 1 := by
  refine ⟨isOpen_univ,field_smooth.contDiffOn,field_picard,?_⟩
  intro z hz
  have hB := abs_le_one hz.1
  rw [field_spatial,ContinuousLinearMap.norm_toSpanSingleton,Real.norm_eq_abs,abs_div,
    abs_of_pos (by norm_num : (0:ℝ)<32)]
  linarith only [hB]

local notation "BB" => (Metric.closedBall (0:ℝ) (1/2))
local notation "J" => (BB ×ˢ I)

private theorem testPair : ((1/4:ℝ), (0:ℝ)) ∈ J := by
  exact ⟨by norm_num [Metric.mem_closedBall,Real.dist_eq],by norm_num⟩

-- Real nonlinear and time-dependent field at a genuinely nonzero
-- start, with the literal positive time part at the boundary clock.
example :
    HasFDerivWithinAt (markedSelectedClockEvaluation field)
      (ContinuousLinearMap.fst ℝ ℝ ℝ+(ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (1/1024:ℝ))
      J ((1/4:ℝ),0) := by
  have hp : (1/4:ℝ) ∈ BB := testPair.1
  have hA := field_window.actual_selected_operator_curve hp
  have hP : markedSelectedVariationalOperator field (1/4) 0 = ContinuousLinearMap.id ℝ ℝ :=
    hA.initial
  have hΓ := (field_picard.limit_solves_unit hp).1
  have hV : markedSelectedClockVelocity field ((1/4:ℝ),0) = (1/1024:ℝ) := by
    change field (markedPicardLimit field (1/4) 0,0) = _
    rw [hΓ]
    norm_num [field]
  have hD := field_window.selected_clock_hasFDerivWithinAt testPair
  change HasFDerivWithinAt (markedSelectedClockEvaluation field)
    ((markedSelectedVariationalOperator field (1/4) 0).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)+
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (markedSelectedClockVelocity field ((1/4:ℝ),0)))
    J ((1/4:ℝ),0) at hD
  rw [hP,ContinuousLinearMap.id_comp,hV] at hD
  exact hD

example : ContDiffOn ℝ 1 (markedSelectedClockEvaluation field) J :=
  field_window.selected_clock_contDiffOn_one

private abbrev P := ℝ × ℝ
private abbrev Cov := P →L[ℝ] ℝ
private abbrev Two := P [⋀^Fin 2]→L[ℝ] ℝ
private abbrev T := (Unit →* ℝ ≃L[ℝ] ℝ)
private def unitR : T := 1
private theorem unitR_cont : Continuous (fun q : Unit × ℝ => unitR q.1 q.2) :=
  continuous_snd

-- An actual original signed-pencil input and its true invariant
-- entry. The same off-mark start has an unrestricted joint interior
-- derivative and a literal derivative within the final clock.
example {O : Set P} {B δ : P → Two} {α : P → Cov}
    (h : MarkedActualMoserPencilData unitR unitR O B δ α) {x : ℝ}
    (hx : (x,(0:ℝ)) ∈ O) :
    let F := markedRelativeMoserVector B δ α
    ∃ S : Set P, ContDiffOn ℝ 1 (markedSelectedClockEvaluation F) (S ×ˢ I) ∧
      ∃ p ∈ S, p.2 ≠ 0 ∧
        HasFDerivAt (markedSelectedClockEvaluation F) (markedSelectedClockDifferential F (p,1/2)) (p,1/2) ∧
        HasFDerivWithinAt (markedSelectedClockEvaluation F) (markedSelectedClockDifferential F (p,1))
          (S ×ˢ I) (p,1) := by
  have hFix (g : Unit) : unitR g x = x := rfl
  obtain ⟨r,_,_,hOpen,hOrigin,hC,_⟩ :=
    exists_actual_marked_closed_clock_joint_C1 unitR unitR unitR_cont unitR_cont h hx hFix
  obtain ⟨ε,hε,hSmall⟩ := Metric.isOpen_iff.1 hOpen (x,(0:ℝ)) hOrigin
  let p : P := (x,ε/2)
  have hp : p ∈ Metric.ball (x,(0:ℝ)) ε := by
    rw [Metric.mem_ball]
    change dist (x,ε/2) (x,(0:ℝ)) < ε
    rw [dist_prod_same_left,Real.dist_eq,sub_zero,abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  have hM := hSmall hp
  exact ⟨markedInvariantCurveEntry (splitLinearRepresentation unitR unitR) (x,0) r,
    hC.closedClockC1,p,hM,(half_pos hε).ne',
    hC.interiorDerivative (p,1/2) ⟨hM,by norm_num⟩,
    hC.closedClockDerivative (p,1) ⟨hM,by norm_num⟩⟩

#print axioms MarkedNativeVariationalCurve.operator_norm_le
#print axioms MarkedNativeVariationalCurve.operator_time_estimate
#print axioms MarkedNativeVariationalCurve.uniform_operator_comparison
#print axioms MarkedSpatialSmallWindow.selected_coefficient_uniform_comparison
#print axioms MarkedSpatialSmallWindow.selected_operator_uniform_comparison
#print axioms MarkedSpatialSmallWindow.selected_operator_time_estimate
#print axioms MarkedSpatialSmallWindow.selected_operator_continuousOn
#print axioms MarkedSpatialSmallWindow.selected_clock_velocity_continuousOn
#print axioms MarkedSpatialSmallWindow.selected_clock_differential_continuousOn
#print axioms MarkedSpatialSmallWindow.selected_clock_time_remainder
#print axioms MarkedSpatialSmallWindow.selected_clock_hasFDerivWithinAt
#print axioms MarkedSpatialSmallWindow.selected_clock_contDiffOn_one
#print axioms MarkedSpatialSmallWindow.selected_joint_C1_on_open_entry
#print axioms exists_actual_marked_closed_clock_joint_C1
end Cannas.ActualCoisotropicAffine
