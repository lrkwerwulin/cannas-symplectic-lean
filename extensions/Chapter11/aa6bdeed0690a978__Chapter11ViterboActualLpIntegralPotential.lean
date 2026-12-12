import CannasHarness.Chapter11ViterboActualLpDualQuadratic
import Mathlib.Analysis.Calculus.MeanValue

/-! Actual integral potential on native L², differentiable under a globally
Lipschitz gradient. No differentiability of the gradient map on L² is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 65000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory Asymptotics
open scoped ContDiff ENNReal NNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualLpIntegralPotential
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpCompactSymmetric
open Ch11ViterboActualFullLpIntegralSymmetry Ch11ViterboActualLpDualQuadratic

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Taylor remainder for a C¹ potential with a globally Lipschitz
gradient is bounded by a genuine quadratic. The constant is not sharpened. -/
theorem actual_viterbo_lipschitz_gradient_taylor (G : E→ℝ) (p : E→E)
    (hG : ∀x,HasFDerivAt G (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p) (x v : E) :
    ‖G (x+v)-G x-⟪p x,v⟫‖≤(L:ℝ)*‖v‖^2 := by
  let F : ℝ→ℝ := fun t=>G (x+t•v)-t*⟪p x,v⟫
  let D : ℝ→ℝ := fun t=>⟪p (x+t•v)-p x,v⟫
  have hF (t : ℝ) : HasDerivAt F (D t) t := by
    have hpath : HasDerivAt (fun r:ℝ=>x+r•v) v t := by
      simpa only [id_eq,one_smul] using ((hasDerivAt_id t).smul_const v).const_add x
    have hline : HasDerivAt (fun r:ℝ=>r*⟪p x,v⟫) ⟪p x,v⟫ t := by
      simpa only [id_eq,one_mul] using (hasDerivAt_id t).mul_const ⟪p x,v⟫
    have hp := ((hG (x+t•v)).comp_hasDerivAt t hpath).sub hline
    rw [innerSL_apply_apply] at hp
    change HasDerivAt F (⟪p (x+t•v),v⟫-⟪p x,v⟫) t at hp
    change HasDerivAt F ⟪p (x+t•v)-p x,v⟫ t
    rw [inner_sub_left]
    exact hp
  have hD (t : ℝ) (ht : t∈Ico (0:ℝ) 1) : ‖D t‖≤(L:ℝ)*‖v‖^2 := by
    have hdiff : ‖p (x+t•v)-p x‖≤(L:ℝ)*‖(x+t•v)-x‖ := by
      simpa only [dist_eq_norm] using hL.dist_le_mul (x+t•v) x
    have hv : ‖(x+t•v)-x‖=t*‖v‖ := by
      rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.1]
    calc
      ‖D t‖≤‖p (x+t•v)-p x‖*‖v‖ := norm_inner_le_norm _ _
      _≤((L:ℝ)*(t*‖v‖))*‖v‖ :=
        mul_le_mul_of_nonneg_right (hdiff.trans_eq (by rw [hv])) (norm_nonneg _)
      _≤_ := by
        have hw : t*‖v‖≤‖v‖ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right ht.2.le (norm_nonneg v)
        rw [mul_assoc,pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw (norm_nonneg v)) L.2
  have hmean := norm_image_sub_le_of_norm_deriv_le_segment_01'
    (fun t _=>(hF t).hasDerivWithinAt) hD
  have he : F 1-F 0=G (x+v)-G x-⟪p x,v⟫ := by simp [F]; ring
  rwa [he] at hmean

omit [InnerProductSpace ℝ E] in
theorem actual_viterbo_native_Lp_gradient_memLp (T : ℝ) (p : E→E) {L : ℝ≥0}
    (hL : LipschitzWith L p) (f : ActualViterboLpForcing E T) :
    MemLp (fun t=>p (f t)) 2 (actualViterboPeriodMeasure T) := by
  have hconst : MemLp (fun _ : ℝ=>‖p 0‖) 2 (actualViterboPeriodMeasure T) := memLp_const _
  have hdom : MemLp (fun t=>(L:ℝ)*‖f t‖+‖p 0‖) 2 (actualViterboPeriodMeasure T) :=
    ((Lp.memLp f).norm.const_smul (L:ℝ)).add hconst
  refine hdom.of_le (hL.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable f)) ?_
  filter_upwards with t
  have hdiff : ‖p (f t)-p 0‖≤(L:ℝ)*‖f t‖ := by
    simpa only [dist_eq_norm,sub_zero] using hL.dist_le_mul (f t) 0
  calc
    ‖p (f t)‖ = ‖(p (f t)-p 0)+p 0‖ := by rw [sub_add_cancel]
    _≤‖p (f t)-p 0‖+‖p 0‖ := norm_add_le _ _
    _≤(L:ℝ)*‖f t‖+‖p 0‖ := add_le_add_left hdiff _
    _≤‖(L:ℝ)*‖f t‖+‖p 0‖‖ := le_abs_self _

def actualViterboNativeLpGradient (T : ℝ) (p : E→E) {L : ℝ≥0}
    (hL : LipschitzWith L p) (f : ActualViterboLpForcing E T) : ActualViterboLpForcing E T :=
  (actual_viterbo_native_Lp_gradient_memLp T p hL f).toLp (fun t=>p (f t))

omit [InnerProductSpace ℝ E] in
theorem actual_viterbo_native_Lp_gradient_ae (T : ℝ) (p : E→E) {L : ℝ≥0}
    (hL : LipschitzWith L p) (f : ActualViterboLpForcing E T) :
    (actualViterboNativeLpGradient T p hL f : ℝ→E) =ᵐ[actualViterboPeriodMeasure T]
      (fun t=>p (f t)) :=
  (actual_viterbo_native_Lp_gradient_memLp T p hL f).coeFn_toLp

def actualViterboIntegralPotential (T : ℝ) (G : E→ℝ) (u : ActualViterboLpForcing E T) : ℝ :=
  ∫ t,G (u t) ∂(actualViterboPeriodMeasure T)

theorem actual_viterbo_integral_potential_integrable (T : ℝ) (G : E→ℝ) (p : E→E)
    (hG : ∀x,HasFDerivAt G (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p) (u : ActualViterboLpForcing E T) :
    Integrable (fun t=>G (u t)) (actualViterboPeriodMeasure T) := by
  have hInt : Integrable (u:ℝ→E) (actualViterboPeriodMeasure T) :=
    actual_viterbo_Lp_forcing_integrable T u
  have hSq := actual_viterbo_Lp_forcing_square_integrable T u
  have hdom : Integrable (fun t=>‖G 0‖+‖p 0‖*‖u t‖+(L:ℝ)*‖u t‖^2)
      (actualViterboPeriodMeasure T) :=
    ((integrable_const _).add (hInt.norm.const_mul _)).add (hSq.const_mul _)
  have hcont : Continuous G := continuous_iff_continuousAt.mpr fun x=>(hG x).continuousAt
  refine hdom.mono' (hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u)) ?_
  filter_upwards with t
  have hTaylor : ‖G (u t)-G 0-⟪p 0,u t⟫‖≤(L:ℝ)*‖u t‖^2 := by
    simpa only [zero_add] using actual_viterbo_lipschitz_gradient_taylor G p hG hL 0 (u t)
  have he : G (u t)=G 0+⟪p 0,u t⟫+(G (u t)-G 0-⟪p 0,u t⟫) := by ring
  calc
    ‖G (u t)‖≤‖G 0+⟪p 0,u t⟫‖+‖G (u t)-G 0-⟪p 0,u t⟫‖ := by
      conv_lhs => rw [he]
      exact norm_add_le _ _
    _≤_ := add_le_add ((norm_add_le _ _).trans
      (add_le_add_right (norm_inner_le_norm _ _) _)) hTaylor

theorem actual_viterbo_integral_potential_remainder (T : ℝ) (G : E→ℝ) (p : E→E)
    (hG : ∀x,HasFDerivAt G (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p) (u v : ActualViterboLpForcing E T) :
    ‖actualViterboIntegralPotential T G (u+v)-actualViterboIntegralPotential T G u-
      actualViterboLpPairing T (actualViterboNativeLpGradient T p hL u) v‖≤(L:ℝ)*‖v‖^2 := by
  let μ := actualViterboPeriodMeasure T
  let grad := actualViterboNativeLpGradient T p hL u
  let R := fun t=>G (u t+v t)-G (u t)-⟪p (u t),v t⟫
  have hI := actual_viterbo_integral_potential_integrable T G p hG hL u
  have hIplus := actual_viterbo_integral_potential_integrable T G p hG hL (u+v)
  have hP := actual_viterbo_memLp_inner_integrable T grad v (Lp.memLp grad) (Lp.memLp v)
  have he :
      actualViterboIntegralPotential T G (u+v)-actualViterboIntegralPotential T G u-
        actualViterboLpPairing T grad v = ∫ t,R t ∂μ := by
    unfold actualViterboIntegralPotential actualViterboLpPairing
    have hD : Integrable (fun t=>G ((u+v) t)-G (u t)) (actualViterboPeriodMeasure T) := hIplus.sub hI
    rw [←integral_sub hIplus hI,←integral_sub hD hP]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add u v,actual_viterbo_native_Lp_gradient_ae T p hL u] with t ht hgrad
    change G ((u+v) t)-G (u t)-⟪grad t,v t⟫=R t
    rw [ht,hgrad]
    rfl
  rw [he]
  have hv := (actual_viterbo_Lp_forcing_square_integrable T v).const_mul (L:ℝ)
  calc
    ‖∫ t,R t ∂μ‖≤∫ t,(L:ℝ)*‖v t‖^2 ∂μ :=
      norm_integral_le_of_norm_le hv (Eventually.of_forall fun t=>
        actual_viterbo_lipschitz_gradient_taylor G p hG hL (u t) (v t))
    _ = _ := by rw [integral_const_mul,actual_viterbo_Lp_sq_norm_eq_energy T v]

theorem actual_viterbo_integral_potential_hasFDerivAt (T : ℝ) (G : E→ℝ) (p : E→E)
    (hG : ∀x,HasFDerivAt G (innerSL ℝ (p x)) x)
    {L : ℝ≥0} (hL : LipschitzWith L p) (u : ActualViterboLpForcing E T) :
    HasFDerivAt (actualViterboIntegralPotential T G)
      (actualViterboLpPairingCLM T (actualViterboNativeLpGradient T p hL u)) u := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero,Asymptotics.isLittleO_iff]
  intro ε hε
  have hLp : 0<(L:ℝ)+1 := by positivity
  have hrad : 0<ε/((L:ℝ)+1) := div_pos hε hLp
  filter_upwards [Metric.ball_mem_nhds (0:ActualViterboLpForcing E T) hrad] with w hw
  have hn : ‖w‖ < ε/((L:ℝ)+1) := by simpa only [Metric.mem_ball,dist_zero_right] using hw
  have hp : (L:ℝ)*‖w‖≤ε := by
    calc
      _≤((L:ℝ)+1)*‖w‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _≤ε := by linarith only [(lt_div_iff₀ hLp).mp hn]
  change ‖actualViterboIntegralPotential T G (u+w)-actualViterboIntegralPotential T G u-
    actualViterboLpPairingCLM T (actualViterboNativeLpGradient T p hL u) w‖≤ε*‖w‖
  rw [actual_viterbo_Lp_pairing_CLM_eval]
  refine (actual_viterbo_integral_potential_remainder T G p hG hL u w).trans ?_
  simpa only [pow_two,mul_assoc] using mul_le_mul_of_nonneg_right hp (norm_nonneg _)

#print axioms actual_viterbo_lipschitz_gradient_taylor
#print axioms actual_viterbo_native_Lp_gradient_memLp
#print axioms actual_viterbo_integral_potential_remainder
#print axioms actual_viterbo_integral_potential_hasFDerivAt
end CannasHarness.Smooth.Ch11ViterboActualLpIntegralPotential

