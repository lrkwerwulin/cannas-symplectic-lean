import CannasHarness.Chapter11ViterboActualNativePositiveSpectralSplit

/-! On the exact flat part of a Hamiltonian, the shifted inverse and
its Fenchel dual are explicitly the quadratic expressions. These
identities hold for actual L² classes on an a.e. plateau, not for an
invented pointwise realization of every L² element. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter MeasureTheory Module End
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualFenchelFlatPlateau
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpIntegralPotential Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualStrongShiftTaylor Ch11ViterboActualShiftedGradientInverse
open Ch11ViterboActualLpDualQuadratic Ch11ViterboActualNativeDualAction
open Ch11ViterboActualLpCompactSymmetric Ch11ViterboActualFenchelHamiltonianCorrespondence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

theorem actual_viterbo_fenchel_flat_point
    {L k : ℝ≥0} (hK : L<k) (H : E→ℝ) (p : E→E)
    (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (hL : LipschitzWith L p)
    (u : E) (h0 : H (((k:ℝ)⁻¹)•u)=0) (hP : p (((k:ℝ)⁻¹)•u)=0) :
    actualViterboShiftInverse hK p hL u=((k:ℝ)⁻¹)•u ∧
      actualViterboFenchelDual k H u=(1/(2*(k:ℝ)))*‖u‖^2 := by
  have hk : 0<(k:ℝ) := (NNReal.coe_nonneg L).trans_lt (NNReal.coe_lt_coe.mpr hK)
  let x : E := ((k:ℝ)⁻¹)•u
  have hEq : actualViterboShiftedGrad k p x=u := by
    change p x+(k:ℝ)•(((k:ℝ)⁻¹)•u)=u
    rw [show p x=0 from hP,zero_add,smul_smul,mul_inv_cancel₀ hk.ne',one_smul]
  have hN : actualViterboShiftInverse hK p hL u=x := by
    rw [←hEq]
    exact actual_viterbo_shift_actual_left_inverse hK p hL x
  refine ⟨hN,?_⟩
  rw [actual_viterbo_fenchel_value_formula hK H p hH hL,hN]
  change ⟪u,((k:ℝ)⁻¹)•u⟫-(H x+((k:ℝ)/2)*‖((k:ℝ)⁻¹)•u‖^2)=_
  rw [show H x=0 from h0,zero_add,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le)]
  field_simp [hk.ne']
  ring

theorem actual_viterbo_native_fenchel_flat_plateau
    (J : E→L[ℝ]E) {L k : ℝ≥0} (hK : L<k) (T : ℝ) (hT : 0≤T)
    (H : E→ℝ) (p : E→E)
    (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (hL : LipschitzWith L p)
    (u : ActualViterboLpForcing E T)
    (hae : ∀ᵐ t ∂(actualViterboPeriodMeasure T), H (((k:ℝ)⁻¹)•u t)=0 ∧ p (((k:ℝ)⁻¹)•u t)=0) :
    let P := actualViterboShiftInverse hK p hL
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
    actualViterboNativeLpGradient T P (actual_viterbo_shift_inverse_lipschitz hK p hL) u=((k:ℝ)⁻¹)•u ∧
      Ψ u= -(1/2:ℝ)*actualViterboLpPairing T (K u) u+(1/(2*(k:ℝ)))*‖u‖^2 := by
  let P := actualViterboShiftInverse hK p hL
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
  let N := actualViterboNativeLpGradient T P (actual_viterbo_shift_inverse_lipschitz hK p hL)
  have hF : ∀ᵐ t ∂(actualViterboPeriodMeasure T),
      P (u t)=((k:ℝ)⁻¹)•u t ∧ actualViterboFenchelDual k H (u t)=(1/(2*(k:ℝ)))*‖u t‖^2 := by
    filter_upwards [hae] with t ht
    exact actual_viterbo_fenchel_flat_point hK H p hH hL (u t) ht.1 ht.2
  change N u=((k:ℝ)⁻¹)•u ∧ Ψ u=_
  constructor
  · apply Lp.ext
    filter_upwards [hF, actual_viterbo_native_Lp_gradient_ae T P
      (actual_viterbo_shift_inverse_lipschitz hK p hL) u,Lp.coeFn_smul ((k:ℝ)⁻¹) u] with t ht hN hS
    rw [hN,hS,Pi.smul_apply,ht.1]
  · have hInt : (∫ t,actualViterboFenchelDual k H (u t) ∂(actualViterboPeriodMeasure T))=
        (∫ t,(1/(2*(k:ℝ)))*‖u t‖^2 ∂(actualViterboPeriodMeasure T)) :=
      integral_congr_ae (hF.mono fun _ ht=>ht.2)
    rw [integral_const_mul,←actual_viterbo_Lp_sq_norm_eq_energy] at hInt
    change -(1/2:ℝ)*actualViterboLpPairing T (K u) u+
      (∫ t,actualViterboFenchelDual k H (u t) ∂(actualViterboPeriodMeasure T))=_
    rw [hInt]

#print axioms actual_viterbo_fenchel_flat_point
#print axioms actual_viterbo_native_fenchel_flat_plateau
end CannasHarness.Smooth.Ch11ViterboActualFenchelFlatPlateau

