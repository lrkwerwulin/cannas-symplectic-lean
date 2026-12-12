import CannasHarness.Chapter11ViterboActualNativeSpectralSignBounds
import CannasHarness.Chapter11ViterboActualShiftedLpAsymptotic

/-! Every actual constant critical trajectory of the native dual
action has value exactly minus T times the Hamiltonian value.
Thus the positive minimax level excludes all the constant
trajectories for the nonnegative flat radial Hamiltonian. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualConstantCriticalValue
open Ch11ViterboActualNativeDualAction Ch11ViterboActualLpDualQuadratic
  Ch11ViterboActualLpCompactSymmetric Ch11ViterboActualLpIntegralPotential
  Ch11ViterboActualFenchelConjugate Ch11ViterboActualStrongShiftTaylor
  Ch11ViterboActualShiftedGradientInverse Ch11ViterboActualShiftedLpAsymptotic
  Ch11ViterboActualFenchelHamiltonianCorrespondence
  Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
  Ch11ViterboActualSmoothPeriodicInverse Ch11ViterboActualContinuousHamiltonianCurve
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_viterbo_native_constant_critical_exact_value
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (u : ActualViterboLpForcing E T)
    (hu : fderiv ℝ (actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)) u=0)
    (x₀ : E) (hx₀ : ∀t∈Icc (0:ℝ) T,actualViterboPeriodicInverse J (k:ℝ) T u t=x₀) :
    actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H) u =
      -T*H x₀ := by
  let x := actualViterboPeriodicInverse J (k:ℝ) T u
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT.le
  let μ := actualViterboPeriodMeasure T
  let Q := actualViterboNativeLpGradient T (actualViterboShiftedGrad k p)
    (actual_viterbo_shifted_grad_lipschitz k p hL)
  let P := actualViterboShiftInverse hBk p hL
  let N := actualViterboNativeLpGradient T P (actual_viterbo_shift_inverse_lipschitz hBk p hL)
  have hx := actual_viterbo_constructed_fenchel_critical_to_hamiltonian J hJ hJi
    hBk T hT.le hn H p hH hL u hu
  let t₀ := T/2
  have ht : t₀∈Ioo (0:ℝ) T := ⟨by dsimp [t₀]; linarith only [hT],by dsimp [t₀]; linarith only [hT]⟩
  have hNear : x=ᶠ[𝓝 t₀](fun _ : ℝ=>x₀) :=
    Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun t hz=>hx₀ t hz
  have hD0 : HasDerivAt x 0 t₀ := (hasDerivAt_const t₀ x₀).congr_of_eventuallyEq hNear
  have hxOp := (hx.2.2 t₀ ht).unique hD0
  change J (p (x t₀))=0 at hxOp
  have hAct : x t₀=x₀ := hx₀ t₀ ⟨ht.1.le,ht.2.le⟩
  rw [hAct] at hxOp
  have hxNorm := congrArg norm hxOp
  rw [hJi,norm_zero] at hxNorm
  have hp0 : p x₀=0 := norm_eq_zero.mp hxNorm
  have hDu := (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hBk T
    hT.le hn H p hH hL u).fderiv
  have hN : N u=K u := sub_eq_zero.mp
    ((actual_viterbo_native_pairing_CLM_zero_iff T (N u-K u)).mp (hDu.symm.trans hu))
  have hUq : Q (K u)=u := by
    rw [←hN]
    exact (actual_viterbo_native_shift_gradients_left_inverse hBk T p hL).1 u
  have hKa : (K u : ℝ→E)=ᵐ[μ] (fun _ : ℝ=>x₀) := by
    filter_upwards [actual_viterbo_Lp_endomorphism_formula_ae J (k:ℝ) T hT.le u,
      (ae_restrict_mem measurableSet_Ioc : ∀ᵐ t ∂μ,t∈Ioc (0:ℝ) T)] with s hs hsI
    exact hs.trans (hx₀ s (Ioc_subset_Icc_self hsI))
  have hUa : (u : ℝ→E)=ᵐ[μ] fun _ : ℝ=>(k:ℝ)•x₀ := by
    have hh : (Q (K u) : ℝ→E)=ᵐ[μ] fun s=>actualViterboShiftedGrad k p ((K u) s) :=
      actual_viterbo_native_Lp_gradient_ae T _ _ (K u)
    rw [hUq] at hh
    filter_upwards [hh,hKa] with s hs hsz
    rw [hs,hsz]
    change p x₀+(k:ℝ)•x₀=(k:ℝ)•x₀
    rw [hp0,zero_add]
  have hμ : μ.real univ=T := by
    simp [μ,actualViterboPeriodMeasure,Measure.real,Measure.restrict_apply,Real.volume_Ioc,
      ENNReal.toReal_ofReal hT.le]
  have hPair : actualViterboLpPairing T (K u) u=T*((k:ℝ)*‖x₀‖^2) := by
    change (∫ s,inner ℝ ((K u) s) (u s) ∂μ)=_
    have he : (∫ s,inner ℝ ((K u) s) (u s) ∂μ)=∫ _s : ℝ,inner ℝ x₀ ((k:ℝ)•x₀) ∂μ := by
      apply integral_congr_ae
      filter_upwards [hKa,hUa] with s hs hsz
      rw [hs,hsz]
    rw [he,real_inner_smul_right,real_inner_self_eq_norm_sq,integral_const,hμ,smul_eq_mul]
  have hpInv : P ((k:ℝ)•x₀)=x₀ := by
    have hh := actual_viterbo_shift_actual_left_inverse hBk p hL x₀
    change P (p x₀+(k:ℝ)•x₀)=x₀ at hh
    rwa [hp0,zero_add] at hh
  have hF : actualViterboFenchelDual k H ((k:ℝ)•x₀)=((k:ℝ)/2)*‖x₀‖^2-H x₀ := by
    have hh := actual_viterbo_fenchel_value_formula hBk H p hH hL ((k:ℝ)•x₀)
    change actualViterboFenchelDual k H ((k:ℝ)•x₀)=
      inner ℝ ((k:ℝ)•x₀) (P ((k:ℝ)•x₀))-actualViterboShiftedHamiltonian k H (P ((k:ℝ)•x₀)) at hh
    rw [hpInv,real_inner_smul_left,real_inner_self_eq_norm_sq] at hh
    rw [hh,actualViterboShiftedHamiltonian]
    ring
  have hInt : actualViterboIntegralPotential T (actualViterboFenchelDual k H) u=
      T*(((k:ℝ)/2)*‖x₀‖^2-H x₀) := by
    have he : (∫ s,actualViterboFenchelDual k H (u s) ∂μ)=
        ∫ _s : ℝ,actualViterboFenchelDual k H ((k:ℝ)•x₀) ∂μ :=
      integral_congr_ae (hUa.mono fun s hs=>congrArg (actualViterboFenchelDual k H) hs)
    change (∫ s,actualViterboFenchelDual k H (u s) ∂μ)=_
    rw [he,integral_const,hμ,smul_eq_mul,hF]
  change -(1/2:ℝ)*actualViterboLpPairing T (K u) u+
      actualViterboIntegralPotential T (actualViterboFenchelDual k H) u=_
  rw [hInt,hPair]
  ring

theorem actual_viterbo_positive_native_critical_not_constant
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0<T)
    (hn : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (h0 : ∀x,0≤H x) (u : ActualViterboLpForcing E T)
    (hu : fderiv ℝ (actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H)) u=0)
    (hPos : 0<actualViterboNativeDualAction J (k:ℝ) T hT.le (actualViterboFenchelDual k H) u) :
    ∃t∈Icc (0:ℝ) T,actualViterboPeriodicInverse J (k:ℝ) T u t≠
      actualViterboPeriodicInverse J (k:ℝ) T u 0 := by
  by_contra! h
  have he := actual_viterbo_native_constant_critical_exact_value J hJ hJi hBk T hT hn H p hH hL
    u hu (actualViterboPeriodicInverse J (k:ℝ) T u 0) h
  rw [he] at hPos
  exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hT]) (h0 _))) hPos

#print axioms actual_viterbo_positive_native_critical_not_constant
end CannasHarness.Smooth.Ch11ViterboActualConstantCriticalValue
