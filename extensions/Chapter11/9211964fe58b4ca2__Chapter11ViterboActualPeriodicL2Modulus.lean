import CannasHarness.Chapter11ViterboActualPeriodicL1Bounds

/-! A genuine L² forcing bound and uniform modulus of continuity for the
smooth inverse of Viterbo's periodic operator. Not a weak derivative theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Filter Function Topology MeasureTheory
open scoped ContDiff

namespace CannasHarness.Smooth.Ch11ViterboActualPeriodicL2Modulus
open Ch11ViterboActualSmoothPeriodicInverse Ch11ViterboActualPeriodicL1Bounds

/-- Cauchy-Schwarz on an actual compact interval, proved by integrating the
square of the difference from the interval mean. -/
theorem actual_interval_integral_le_sqrt_square (p : ℝ → ℝ) (hp : Continuous p)
    {s t : ℝ} (hst : s≤t) :
    (∫ u in s..t,p u) ≤ Real.sqrt ((t-s)*(∫ u in s..t,(p u)^2)) := by
  rcases hst.eq_or_lt with h | h
  · subst t
    simp
  let d : ℝ := t-s
  let A : ℝ := ∫ u in s..t,p u
  let B : ℝ := ∫ u in s..t,(p u)^2
  let c : ℝ := A/d
  have hd : 0<d := sub_pos.mpr h
  have hAc : d*c=A := by
    dsimp [c]
    field_simp
  have hpoly : (∫ u in s..t,(p u-c)^2) = B-(2*c)*A+d*c^2 := by
    calc
      (∫ u in s..t,(p u-c)^2) = ∫ u in s..t,((p u)^2-(2*c)*p u)+c^2 := by
        apply intervalIntegral.integral_congr
        intro u _
        ring
      _ = (∫ u in s..t,(p u)^2-(2*c)*p u) + ∫ _ in s..t,c^2 := by
        apply intervalIntegral.integral_add
        · exact ((hp.pow 2).sub (continuous_const.mul hp)).intervalIntegrable s t
        · exact continuous_const.intervalIntegrable s t
      _ = B-(2*c)*A+d*c^2 := by
        have hmul : IntervalIntegrable (fun u=>2*c*p u) volume s t :=
          (continuous_const.mul hp).intervalIntegrable s t
        rw [intervalIntegral.integral_sub ((hp.pow 2).intervalIntegrable s t) hmul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const]
        rfl
  have hnon : 0≤B-(2*c)*A+d*c^2 := by
    rw [←hpoly]
    exact intervalIntegral.integral_nonneg_of_forall h.le (fun u=>sq_nonneg (p u-c))
  apply Real.le_sqrt_of_sq_le
  change A^2≤d*B
  rw [←hAc] at hnon ⊢
  nlinarith only [mul_nonneg hd.le hnon]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def actualViterboEnergy (T : ℝ) (f : ℝ→E) : ℝ :=
  ∫ u in (0:ℝ)..T, ‖f u‖^2

omit [NormedSpace ℝ E] in
theorem actual_viterbo_energy_nonneg (T : ℝ) (hT : 0≤T) (f : ℝ→E) :
    0≤actualViterboEnergy T f := by
  exact intervalIntegral.integral_nonneg_of_forall hT (fun u=>sq_nonneg ‖f u‖)

omit [NormedSpace ℝ E] in
theorem actual_viterbo_L1_le_energy (T : ℝ) (f : ℝ→E) (hf : Continuous f)
    {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    (∫ u in s..t,‖f u‖) ≤ Real.sqrt ((t-s)*actualViterboEnergy T f) := by
  refine (actual_interval_integral_le_sqrt_square (fun u=>‖f u‖) hf.norm hst).trans ?_
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
    (intervalIntegral.integral_mono_interval hs hst ht
      (Eventually.of_forall fun u=>sq_nonneg ‖f u‖)
      ((hf.norm.pow 2).intervalIntegrable 0 T)) (sub_nonneg.mpr hst))

theorem actual_viterbo_inverse_uniform_energy_bound (J : E→L[ℝ]E) (k T : ℝ)
    (f : ℝ→E) (hf : ContDiff ℝ ∞ f) {t : ℝ} (ht₀ : 0≤t) (ht : t≤T) :
    ‖actualViterboPeriodicInverse J k T f t‖≤
      actualViterboL1BoundConst J k T*Real.sqrt (T*actualViterboEnergy T f) := by
  refine (actual_viterbo_inverse_actual_L1_bound J k T f hf ht₀ ht).trans ?_
  apply mul_le_mul_of_nonneg_left _ (actual_viterbo_L1_const_nonneg J k T)
  simpa only [sub_zero] using
    actual_viterbo_L1_le_energy T f hf.continuous le_rfl (ht₀.trans ht) le_rfl

variable [CompleteSpace E]

theorem actual_viterbo_inverse_L2_modulus (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v)
    (k T : ℝ) (f : ℝ→E) (hf : ContDiff ℝ ∞ f)
    {s t : ℝ} (hs : 0≤s) (hst : s≤t) (ht : t≤T) :
    ‖actualViterboPeriodicInverse J k T f t-actualViterboPeriodicInverse J k T f s‖≤
      ‖J‖*Real.sqrt ((t-s)*actualViterboEnergy T f)+(t-s)*(|k| * ‖J‖*
        actualViterboL1BoundConst J k T)*Real.sqrt (T*actualViterboEnergy T f) := by
  let x := actualViterboPeriodicInverse J k T f
  let C : ℝ := |k| * ‖J‖*actualViterboL1BoundConst J k T
  let A : ℝ := ∫ u in (0:ℝ)..T,‖f u‖
  have hx : ContDiff ℝ ∞ x := actual_viterbo_periodic_inverse_smooth J k T f hf
  have hxd : Continuous (deriv x) := hx.continuous_deriv (by simp)
  have hft : (∫ u in s..t,deriv x u)=x t-x s :=
    intervalIntegral.integral_deriv_eq_sub
      (fun u _=>hx.differentiable (by simp) u) (hxd.intervalIntegrable s t)
  have hC : 0≤C := mul_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))
    (actual_viterbo_L1_const_nonneg J k T)
  have h1 : (∫ u in (0:ℝ)..T,‖f u‖) ≤ Real.sqrt (T*actualViterboEnergy T f) := by
    simpa only [sub_zero] using
      actual_viterbo_L1_le_energy T f hf.continuous le_rfl (hs.trans (hst.trans ht)) le_rfl
  have hnf : Continuous (fun u=>‖J‖*‖f u‖) := continuous_const.mul hf.continuous.norm
  change ‖x t-x s‖≤_
  calc
    ‖x t-x s‖ ≤ ∫ u in s..t,‖deriv x u‖ := by
      rw [←hft]
      exact intervalIntegral.norm_integral_le_integral_norm hst
    _ ≤ ∫ u in s..t,‖J‖*‖f u‖+C*A := by
      refine intervalIntegral.integral_mono_on hst (hxd.norm.intervalIntegrable s t)
        ((hnf.add continuous_const).intervalIntegrable s t) ?_
      intro u hu
      exact actual_viterbo_inverse_derivative_L1_bound J hJ k T f hf
        (hs.trans hu.1) (hu.2.trans ht)
    _ = ‖J‖*(∫ u in s..t,‖f u‖)+(t-s)*C*A := by
      rw [intervalIntegral.integral_add (hnf.intervalIntegrable s t)
        (continuous_const.intervalIntegrable s t), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    _ ≤ _ := by
      refine add_le_add (mul_le_mul_of_nonneg_left
        (actual_viterbo_L1_le_energy T f hf.continuous hs hst ht) (norm_nonneg _)) ?_
      exact mul_le_mul_of_nonneg_left h1 (mul_nonneg (sub_nonneg.mpr hst) hC)

#print axioms actual_interval_integral_le_sqrt_square
#print axioms actual_viterbo_L1_le_energy
#print axioms actual_viterbo_inverse_uniform_energy_bound
#print axioms actual_viterbo_inverse_L2_modulus
end CannasHarness.Smooth.Ch11ViterboActualPeriodicL2Modulus

