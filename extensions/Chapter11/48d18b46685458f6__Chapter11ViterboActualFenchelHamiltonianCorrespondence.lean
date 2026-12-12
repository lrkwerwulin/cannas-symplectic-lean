import CannasHarness.Chapter11ViterboActualFenchelConjugate
import CannasHarness.Chapter11ViterboActualCriticalHamiltonianCorrespondence

/-! The constructed Fenchel potential now supplies the two actual inverse
gradients in the genuine dual/Hamiltonian correspondence. No existence of
a nonconstant critical point is asserted. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 70000000
set_option synthInstance.maxHeartbeats 300000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped ContDiff NNReal ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualFenchelHamiltonianCorrespondence
open Ch11ViterboActualShiftedGradientInverse Ch11ViterboActualStrongShiftTaylor
open Ch11ViterboActualFenchelConjugate Ch11ViterboActualNativeDualAction
open Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualCriticalHamiltonianCorrespondence
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualSmoothPeriodicInverse
open Ch11ViterboActualLpIntegralPotential Ch11ViterboActualLpDualQuadratic
open Ch11ViterboActualLpEndomorphism Ch11ViterboActualLpCompactSymmetric
open Ch11ViterboActualFullLpIntegralSymmetry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
theorem actual_viterbo_shift_velocity_cancels (J : E→L[ℝ]E) (k : ℝ≥0) (p : E→E) :
    actualViterboShiftedHamiltonianVelocity J (k:ℝ) (actualViterboShiftedGrad k p)=
      (fun x=>J (p x)) := by
  funext x
  unfold actualViterboShiftedHamiltonianVelocity actualViterboShiftedGrad
  rw [map_add,map_smul,add_sub_cancel_right]

theorem actual_viterbo_constructed_fenchel_dual_hasFDerivAt (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (u : ActualViterboLpForcing E T) :
    let P := actualViterboShiftInverse hBk p hL
    let G := actualViterboFenchelDual k H
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    HasFDerivAt (actualViterboNativeDualAction J (k:ℝ) T hT G)
      (actualViterboLpPairingCLM T
        (actualViterboNativeLpGradient T P (actual_viterbo_shift_inverse_lipschitz hBk p hL) u-K u)) u :=
  actual_viterbo_native_dual_hasFDerivAt J hJ hJi k T hT hn
    (actualViterboFenchelDual k H) (actualViterboShiftInverse hBk p hL)
    (actual_viterbo_fenchel_dual_hasFDerivAt hBk H p hH hL)
    (actual_viterbo_shift_inverse_lipschitz hBk p hL) u

theorem actual_viterbo_constructed_fenchel_critical_to_hamiltonian (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (f : ActualViterboLpForcing E T)
    (hc : fderiv ℝ (actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)) f=0) :
    ActualViterboHamiltonianCurve (fun x=>J (p x)) T (actualViterboPeriodicInverse J (k:ℝ) T f) := by
  have hQ : Continuous (actualViterboShiftedGrad k p) :=
    hL.continuous.add (continuous_const.smul continuous_id)
  obtain ⟨hx,_⟩ := actual_viterbo_dual_critical_to_ordinary_hamiltonian J hJ hJi k T hT hn
    (actualViterboFenchelDual k H) (actualViterboShiftInverse hBk p hL)
    (actualViterboShiftedGrad k p) (actual_viterbo_fenchel_dual_hasFDerivAt hBk H p hH hL)
    (actual_viterbo_shift_inverse_lipschitz hBk p hL) hQ
    (actual_viterbo_shift_actual_right_inverse hBk p hL) f hc
  rwa [actual_viterbo_shift_velocity_cancels] at hx

theorem actual_viterbo_constructed_fenchel_hamiltonian_to_critical (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (x : ℝ→E)
    (hx : ActualViterboHamiltonianCurve (fun x=>J (p x)) T x) :
    ∃ f : ActualViterboLpForcing E T,
      fderiv ℝ (actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)) f=0 ∧
      EqOn x (actualViterboPeriodicInverse J (k:ℝ) T f) (Icc 0 T) ∧
      (f : ℝ→E) =ᵐ[actualViterboPeriodMeasure T] (fun t=>p (x t)+(k:ℝ)•x t) := by
  have hQ : Continuous (actualViterboShiftedGrad k p) :=
    hL.continuous.add (continuous_const.smul continuous_id)
  rw [←actual_viterbo_shift_velocity_cancels J k p] at hx
  exact actual_viterbo_ordinary_hamiltonian_to_dual_critical J hJ hJi k T hT hn
    (actualViterboFenchelDual k H) (actualViterboShiftInverse hBk p hL)
    (actualViterboShiftedGrad k p) (actual_viterbo_fenchel_dual_hasFDerivAt hBk H p hH hL)
    (actual_viterbo_shift_inverse_lipschitz hBk p hL) hQ
    (actual_viterbo_shift_actual_left_inverse hBk p hL) x hx

theorem actual_viterbo_fenchel_integral_strong_support {L k : ℝ≥0}
    (hBk : L<k) (T : ℝ) (H : E→ℝ) (p : E→E)
    (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (hL : LipschitzWith L p)
    (u v : ActualViterboLpForcing E T) :
    let G := actualViterboFenchelDual k H
    let P := actualViterboShiftInverse hBk p hL
    let N := actualViterboNativeLpGradient T P (actual_viterbo_shift_inverse_lipschitz hBk p hL)
    actualViterboIntegralPotential T G u+actualViterboLpPairing T (N u) v+
      (1/(2*((k:ℝ)+(L:ℝ))))*‖v‖^2≤actualViterboIntegralPotential T G (u+v) := by
  let μ := actualViterboPeriodMeasure T
  let G := actualViterboFenchelDual k H
  let P := actualViterboShiftInverse hBk p hL
  let hP := actual_viterbo_shift_inverse_lipschitz hBk p hL
  let N := actualViterboNativeLpGradient T P hP
  let C : ℝ := 1/(2*((k:ℝ)+(L:ℝ)))
  have hGP := actual_viterbo_fenchel_dual_hasFDerivAt hBk H p hH hL
  have hI := actual_viterbo_integral_potential_integrable T G P hGP hP u
  have hIplus := actual_viterbo_integral_potential_integrable T G P hGP hP (u+v)
  have hPair := actual_viterbo_memLp_inner_integrable T (N u) v (Lp.memLp (N u)) (Lp.memLp v)
  have hSq := (actual_viterbo_Lp_forcing_square_integrable T v).const_mul C
  change (∫ t,G (u t) ∂μ)+(∫ t,⟪N u t,v t⟫ ∂μ)+C*‖v‖^2≤∫ t,G ((u+v) t) ∂μ
  rw [actual_viterbo_Lp_sq_norm_eq_energy T v,←integral_const_mul,
    ←integral_add hI hPair]
  have hi : Integrable (fun t=>G (u t)+⟪N u t,v t⟫) μ := hI.add hPair
  rw [←integral_add hi hSq]
  apply integral_mono_ae (hi.add hSq) hIplus
  filter_upwards [Lp.coeFn_add u v,actual_viterbo_native_Lp_gradient_ae T P hP u] with t ht hNt
  change G (u t)+⟪N u t,v t⟫+C*‖v t‖^2≤G ((u+v) t)
  rw [ht,hNt]
  exact actual_viterbo_fenchel_dual_strong_support hBk H p hH hL (u t) (v t)

#print axioms actual_viterbo_constructed_fenchel_dual_hasFDerivAt
#print axioms actual_viterbo_constructed_fenchel_critical_to_hamiltonian
#print axioms actual_viterbo_constructed_fenchel_hamiltonian_to_critical
#print axioms actual_viterbo_fenchel_integral_strong_support
end CannasHarness.Smooth.Ch11ViterboActualFenchelHamiltonianCorrespondence

