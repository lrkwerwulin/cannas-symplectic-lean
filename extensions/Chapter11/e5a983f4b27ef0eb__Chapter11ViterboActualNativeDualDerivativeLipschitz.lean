import CannasHarness.Chapter11ViterboActualNativeComplementMinimizer

/-! The gradient lift to the actual native L² quotient preserves
Lipschitz constants. Hence the Fréchet derivative of the genuine dual
action is globally Lipschitz with the explicit operator-norm bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 70000000
set_option synthInstance.maxHeartbeats 450000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualNativeDualDerivativeLipschitz
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpIntegralPotential Ch11ViterboActualLpDualQuadratic
open Ch11ViterboActualLpCompactSymmetric Ch11ViterboActualNativeDualAction
open Ch11ViterboActualShiftedGradientInverse Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualFenchelHamiltonianCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem actual_viterbo_native_Lp_gradient_lipschitz (T : ℝ) (p : E→E)
    {L : ℝ≥0} (hL : LipschitzWith L p) :
    LipschitzWith L (actualViterboNativeLpGradient T p hL) := by
  let N := actualViterboNativeLpGradient T p hL
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm]
  change ‖N u-N v‖≤(L:ℝ)*‖u-v‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _))).mp
  rw [mul_pow,actual_viterbo_Lp_sq_norm_eq_energy,actual_viterbo_Lp_sq_norm_eq_energy,←integral_const_mul]
  apply integral_mono_ae
    (actual_viterbo_Lp_forcing_square_integrable T (N u-N v))
    ((actual_viterbo_Lp_forcing_square_integrable T (u-v)).const_mul ((L:ℝ)^2))
  filter_upwards [Lp.coeFn_sub (N u) (N v),Lp.coeFn_sub u v,
    actual_viterbo_native_Lp_gradient_ae T p hL u,actual_viterbo_native_Lp_gradient_ae T p hL v]
    with t hsub₁ hsub₂ hu hv
  rw [hsub₁,hsub₂,Pi.sub_apply,Pi.sub_apply,hu,hv,←mul_pow]
  have h := hL.dist_le_mul (u t) (v t)
  rw [dist_eq_norm,dist_eq_norm] at h
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg L.2 (norm_nonneg _))).mpr h

variable [CompleteSpace E]

theorem actual_viterbo_native_fenchel_dual_derivative_lipschitz (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) :
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
    LipschitzWith ((k-L)⁻¹+‖K‖₊) (fderiv ℝ Ψ) := by
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
  let P := actualViterboShiftInverse hBk p hL
  let hP := actual_viterbo_shift_inverse_lipschitz hBk p hL
  let N := actualViterboNativeLpGradient T P hP
  let B := actualViterboLpPairingCLM (E:=E) T
  have hD (u : ActualViterboLpForcing E T) : fderiv ℝ Ψ u=B (N u-K u) :=
    (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hBk T hT hn H p hH hL u).fderiv
  have hB (w : ActualViterboLpForcing E T) : ‖B w‖≤‖w‖ :=
    (B w).opNorm_le_bound (norm_nonneg _) (actual_viterbo_Lp_pairing_norm_le T w)
  have hN : LipschitzWith ((k-L)⁻¹) N := actual_viterbo_native_Lp_gradient_lipschitz T P hP
  change LipschitzWith ((k-L)⁻¹+‖K‖₊) (fderiv ℝ Ψ)
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_norm,dist_eq_norm,hD u,hD v,←map_sub]
  have h1 := hN.dist_le_mul u v
  rw [dist_eq_norm,dist_eq_norm] at h1
  have e : (N u-K u)-(N v-K v)=(N u-N v)-(K u-K v) := by abel
  calc
    _≤‖(N u-K u)-(N v-K v)‖ := hB _
    _=‖(N u-N v)-(K u-K v)‖ := congrArg norm e
    _≤‖N u-N v‖+‖K u-K v‖ := norm_sub_le _ _
    _≤(((k-L)⁻¹:ℝ≥0):ℝ)*‖u-v‖+‖K‖*‖u-v‖ := by
      rw [←map_sub]
      exact add_le_add h1 (K.le_opNorm (u-v))
    _=_ := by rw [NNReal.coe_add,coe_nnnorm]; ring

#print axioms actual_viterbo_native_Lp_gradient_lipschitz
#print axioms actual_viterbo_native_fenchel_dual_derivative_lipschitz
end CannasHarness.Smooth.Ch11ViterboActualNativeDualDerivativeLipschitz
