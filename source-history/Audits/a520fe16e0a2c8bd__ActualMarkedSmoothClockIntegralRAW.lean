import CannasHarness.Chapter30MarkedActualSmoothPicardSteps

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 650000

noncomputable section
namespace Cannas.ActualCoisotropicAffine
open Set
open scoped ContDiff Topology

local notation "I" => (Icc (0 : ℝ) 1)
local notation "Clock" => Set.prod (univ : Set ℝ) I

private def integrand (z : ℝ × ℝ) : ℝ := z.1*z.2

private def spatial (z : ℝ × ℝ) : ℝ →L[ℝ] ℝ :=
  z.2 • ContinuousLinearMap.id ℝ ℝ

private theorem integrand_smooth : ContDiff ℝ ∞ integrand :=
  contDiff_fst.mul contDiff_snd

private theorem spatial_actual (p t : ℝ) :
    HasFDerivAt (fun q => integrand (q,t)) (spatial (p,t)) p := by
  have he : (fun q => integrand (q,t)) = (spatial (p,t) : ℝ → ℝ) := by
    funext q
    change q*t = t*q
    exact mul_comm _ _
  rw [he]
  exact (spatial (p,t)).hasFDerivAt

private theorem actual_value (p : ℝ) {t : ℝ} (ht : t ∈ I) :
    markedClockParameterIntegral integrand (p,t) = p*t^2/2 := by
  let g : ℝ → ℝ := fun s => p*s^2/2
  have hg (s : ℝ) : HasDerivAt g (integrand (p,s)) s := by
    have hPow : HasDerivAt (fun x : ℝ => x^2) (2*s) s := by
      simpa using (hasDerivAt_pow 2 s)
    have hC : HasDerivAt g (p*(2*s)/2) s := (hPow.const_mul p).div_const 2
    have hv : p*(2*s)/2 = integrand (p,s) := by
      unfold integrand
      ring
    rwa [hv] at hC
  have hF : ContinuousOn (fun s => integrand (p,s)) I :=
    (continuous_const.mul continuous_id).continuousOn
  have h := marked_endpoint_integral_eq_sub_of_hasDerivWithinAt isCompact_Icc (convex_Icc 0 1)
    hF (fun s _ => (hg s).hasDerivWithinAt) (show (0:ℝ) ∈ I by norm_num) ht
  change markedClockParameterIntegral integrand (p,t) = g t-g 0 at h
  simpa [g] using h

private theorem exact_clock_integral_differential (p : ℝ) {t : ℝ} (ht : t ∈ I)
    (v : ℝ × ℝ) :
    markedClockIntegralDifferential integrand spatial (p,t) v = v.1*t^2/2+v.2*(p*t) := by
  have hsp : ContinuousOn (fun s : ℝ => spatial (p,s)) I :=
    (continuous_id.smul continuous_const).continuousOn
  rw [marked_clock_integral_differential_apply]
  have hEval := marked_endpoint_integral_eval_clm isCompact_Icc (convex_Icc 0 1)
    hsp (show (0:ℝ) ∈ I by norm_num) ht v.1
  change markedClockParameterIntegral spatial (p,t) v.1 =
    markedEndpointIntegral (fun s : ℝ => spatial (p,s) v.1) 0 t at hEval
  have hMap : (fun s : ℝ => spatial (p,s) v.1) = (fun s => integrand (v.1,s)) := by
    funext s
    change s*v.1 = v.1*s
    exact mul_comm _ _
  rw [hMap] at hEval
  change markedClockParameterIntegral spatial (p,t) v.1 =
    markedClockParameterIntegral integrand (v.1,t) at hEval
  rw [hEval,actual_value v.1 ht]
  rfl

-- Direct calculation of the same signed finite-mesh primitive,
-- not a postulated parameter-antiderivative.
example (p t : ℝ) (ht : t ∈ I) :
    markedClockParameterIntegral integrand (p,t) = p*t^2/2 :=
  actual_value p ht

-- Exact tangential and time contributions in the derivative at the
-- actual closed boundary t=1; its type still says "within".
example (p : ℝ) :
    HasFDerivWithinAt (markedClockParameterIntegral integrand)
      (markedClockIntegralDifferential integrand spatial (p,1)) Clock (p,1) ∧
    ∀ u v : ℝ, markedClockIntegralDifferential integrand spatial (p,1) (u,v) = u/2+v*p := by
  have hsp : ContinuousOn spatial Clock := (continuous_snd.smul continuous_const).continuousOn
  have hB : (1:ℝ) ∈ I := by norm_num
  refine ⟨marked_clock_integral_joint_hasFDerivWithinAt (z := (p,1)) isOpen_univ
    integrand_smooth.continuous.continuousOn hsp (fun q _ s _ => spatial_actual q s) ⟨mem_univ _,hB⟩,?_⟩
  intro u v
  simpa using exact_clock_integral_differential p hB (u,v)

-- Both actual fixed endpoints have unrestricted smoothness in the
-- spatial parameter and the literal family is jointly smooth within.
example :
    ContDiffOn ℝ ∞ (markedClockParameterIntegral integrand) Clock ∧
    ContDiff ℝ ∞ (fun p => markedClockParameterIntegral integrand (p,0)) ∧
    ContDiff ℝ ∞ (fun p => markedClockParameterIntegral integrand (p,1)) := by
  refine ⟨marked_clock_parameter_integral_contDiffOn_infty isOpen_univ integrand_smooth.contDiffOn,?_ ,?_⟩
  · exact contDiffOn_univ.1 (marked_clock_parameter_integral_fixed_clock_contDiffOn
      isOpen_univ integrand_smooth.contDiffOn (by norm_num))
  · exact contDiffOn_univ.1 (marked_clock_parameter_integral_fixed_clock_contDiffOn
      isOpen_univ integrand_smooth.contDiffOn (by norm_num))

-- The actual marked pencil finite iterates, not a newly chosen sequence.
example {E N : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup N] [NormedSpace ℝ N] [CompleteSpace N]
    {B δ : E × N → ((E × N) [⋀^Fin 2]→L[ℝ] ℝ)} {α : E × N → (E × N →L[ℝ] ℝ)}
    {O : Set (E × N)} {c : E × N} {r : ℝ}
    (W : MarkedSpatialSmallWindow (markedRelativeMoserVector B δ α)
      (markedPencilLocus B δ (markedRadialCore O)) c r) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun z : (E × N) × ℝ =>
      markedPicardSteps (markedRelativeMoserVector B δ α) z.1 n z.2) (Metric.ball c (r/2) ×ˢ I) :=
  W.actual_finite_picard_steps_contDiffOn_infty Metric.isOpen_ball Metric.ball_subset_closedBall n

#print axioms marked_endpoint_integral_add_integrands
#print axioms marked_endpoint_integral_map_clm
#print axioms marked_endpoint_integral_eval_clm
#print axioms marked_compact_clock_integral_spatial_remainder
#print axioms marked_clock_integral_joint_hasFDerivWithinAt
#print axioms marked_closed_clock_spatial_derivative_is_actual
#print axioms marked_clock_parameter_integral_contDiffOn_nat
#print axioms marked_clock_parameter_integral_contDiffOn_infty
#print axioms marked_clock_parameter_integral_fixed_clock_contDiffOn
#print axioms marked_picard_update_contDiffOn_infty
#print axioms MarkedSpatialSmallWindow.actual_finite_picard_steps_contDiffOn_infty
end Cannas.ActualCoisotropicAffine
