import CannasHarness.Chapter11ViterboActualFenchelHamiltonianCorrespondence
import Mathlib.Tactic.Module

/-! Actual lifted inverse-gradient asymptotics for a Hamiltonian with
globally bounded deviation from a scalar linear slope. All estimates
are on the native period L² carrier and survive AE quotients. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 75000000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualShiftedLpAsymptotic
open Ch11ViterboActualShiftedGradientInverse Ch11ViterboActualPeriodicLpRepresentative
open Ch11ViterboActualLpIntegralPotential Ch11ViterboActualLpDualQuadratic

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem actual_viterbo_shifted_grad_lipschitz (k : ℝ≥0) (p : E→E) {L : ℝ≥0}
    (hL : LipschitzWith L p) : LipschitzWith (L+k) (actualViterboShiftedGrad k p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  have hb := hL.dist_le_mul x y
  rw [dist_eq_norm,dist_eq_norm] at hb
  rw [dist_eq_norm,dist_eq_norm]
  change ‖p x+(k:ℝ)•x-(p y+(k:ℝ)•y)‖≤((L+k:ℝ≥0):ℝ)*‖x-y‖
  have he : p x+(k:ℝ)•x-(p y+(k:ℝ)•y)=(p x-p y)+(k:ℝ)•(x-y) := by
    rw [smul_sub]; abel
  rw [he]
  calc
    _≤‖p x-p y‖+‖(k:ℝ)•(x-y)‖ := norm_add_le _ _
    _≤(L:ℝ)*‖x-y‖+(k:ℝ)*‖x-y‖ := by
      have hkn : ‖(k:ℝ)‖=(k:ℝ) := Real.norm_of_nonneg (NNReal.coe_nonneg k)
      rw [norm_smul,hkn]
      exact add_le_add_left hb _
    _=_ := by rw [NNReal.coe_add,add_mul]

variable [CompleteSpace E]

theorem actual_viterbo_shift_inverse_pointwise_asymptotic {L k : ℝ≥0} (hBk : L<k)
    (p : E→E) (hL : LipschitzWith L p) (ell B : ℝ)
    (hA : (k:ℝ)+ell≠0) (hB : ∀x,‖p x-ell•x‖≤B) (u : E) :
    ‖actualViterboShiftInverse hBk p hL u-((k:ℝ)+ell)⁻¹•u‖≤‖((k:ℝ)+ell)⁻¹‖*B := by
  let x := actualViterboShiftInverse hBk p hL u
  let a := (k:ℝ)+ell
  have hu : u=p x+(k:ℝ)•x := (actual_viterbo_shift_actual_right_inverse hBk p hL u).symm
  have he : u=a•x+(p x-ell•x) := by
    rw [hu]; dsimp [a]; module
  have h : x-a⁻¹•u= -(a⁻¹•(p x-ell•x)) := by
    rw [he,smul_add,smul_smul,inv_mul_cancel₀ hA,one_smul]
    abel
  change ‖x-a⁻¹•u‖≤‖a⁻¹‖*B
  rw [h,norm_neg,norm_smul]
  exact mul_le_mul_of_nonneg_left (hB x) (norm_nonneg _)

theorem actual_viterbo_native_shift_gradients_left_inverse {L k : ℝ≥0} (hBk : L<k)
    (T : ℝ) (p : E→E) (hL : LipschitzWith L p) :
    let Q := actualViterboNativeLpGradient T (actualViterboShiftedGrad k p)
      (actual_viterbo_shifted_grad_lipschitz k p hL)
    let P := actualViterboNativeLpGradient T (actualViterboShiftInverse hBk p hL)
      (actual_viterbo_shift_inverse_lipschitz hBk p hL)
    LeftInverse Q P ∧ RightInverse Q P := by
  let q := actualViterboShiftedGrad k p
  let hq := actual_viterbo_shifted_grad_lipschitz k p hL
  let p' := actualViterboShiftInverse hBk p hL
  let hp' := actual_viterbo_shift_inverse_lipschitz hBk p hL
  let Q := actualViterboNativeLpGradient T q hq
  let P := actualViterboNativeLpGradient T p' hp'
  constructor
  · intro u
    apply Lp.ext
    filter_upwards [actual_viterbo_native_Lp_gradient_ae T q hq (P u),
      actual_viterbo_native_Lp_gradient_ae T p' hp' u] with t ht htu
    change Q (P u) t=u t
    rw [ht,htu]
    exact actual_viterbo_shift_actual_right_inverse hBk p hL (u t)
  · intro u
    apply Lp.ext
    filter_upwards [actual_viterbo_native_Lp_gradient_ae T p' hp' (Q u),
      actual_viterbo_native_Lp_gradient_ae T q hq u] with t ht htu
    change P (Q u) t=u t
    rw [ht,htu]
    exact actual_viterbo_shift_actual_left_inverse hBk p hL (u t)

theorem actual_viterbo_native_lp_shift_inverse_asymptotic {L k : ℝ≥0} (hBk : L<k)
    (T : ℝ) (hT : 0≤T) (p : E→E) (hL : LipschitzWith L p) (ell B : ℝ)
    (hA : (k:ℝ)+ell≠0) (hB : ∀x,‖p x-ell•x‖≤B)
    (u : ActualViterboLpForcing E T) :
    let N := actualViterboNativeLpGradient T (actualViterboShiftInverse hBk p hL)
      (actual_viterbo_shift_inverse_lipschitz hBk p hL)
    let a := (k:ℝ)+ell
    ‖N u-a⁻¹•u‖≤(‖a⁻¹‖*B)*Real.sqrt T := by
  let P := actualViterboShiftInverse hBk p hL
  let hP := actual_viterbo_shift_inverse_lipschitz hBk p hL
  let N := actualViterboNativeLpGradient T P hP
  let a := (k:ℝ)+ell
  let C := ‖a⁻¹‖*B
  let μ := actualViterboPeriodMeasure T
  have hC : 0≤C := mul_nonneg (norm_nonneg _) ((norm_nonneg _).trans (hB 0))
  have hμ : μ.real univ=T := by
    simp [μ,actualViterboPeriodMeasure,Measure.real,Measure.restrict_apply,Real.volume_Ioc,
      ENNReal.toReal_ofReal hT]
  change ‖N u-a⁻¹•u‖≤C*Real.sqrt T
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hT,actual_viterbo_Lp_sq_norm_eq_energy]
  have he : (∫ _t : ℝ,C^2 ∂μ)=C^2*T := by
    rw [integral_const,hμ,smul_eq_mul,mul_comm]
  rw [←he]
  apply integral_mono_ae (actual_viterbo_Lp_forcing_square_integrable T (N u-a⁻¹•u))
    (integrable_const _)
  filter_upwards [Lp.coeFn_sub (N u) (a⁻¹•u),Lp.coeFn_smul a⁻¹ u,
    actual_viterbo_native_Lp_gradient_ae T P hP u] with t ht hs hp
  rw [ht,Pi.sub_apply,hs,hp]
  apply (sq_le_sq₀ (norm_nonneg _) hC).mpr
  exact actual_viterbo_shift_inverse_pointwise_asymptotic hBk p hL ell B hA hB (u t)

#print axioms actual_viterbo_native_shift_gradients_left_inverse
#print axioms actual_viterbo_native_lp_shift_inverse_asymptotic
end CannasHarness.Smooth.Ch11ViterboActualShiftedLpAsymptotic
