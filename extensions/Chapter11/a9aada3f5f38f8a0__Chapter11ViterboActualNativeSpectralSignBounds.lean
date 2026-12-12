import CannasHarness.Chapter11ViterboActualFlatProfileLowerBound
import CannasHarness.Chapter11ViterboActualFenchelHamiltonianCorrespondence

/-! Actual pointwise Fenchel upper estimate on a quadratic lower
Hamiltonian, then the corresponding integral and spectral sign
bound for the genuine native L² dual action. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 320000
noncomputable section
open Set Function Filter Topology MeasureTheory
open scoped NNReal ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualNativeSpectralSignBounds
open Ch11ViterboActualFlatProfileLowerBound Ch11ViterboActualFlatGaugeHamiltonian
open Ch11ViterboActualFenchelConjugate Ch11ViterboActualStrongShiftTaylor
open Ch11ViterboActualShiftedGradientInverse Ch11ViterboActualLpIntegralPotential
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpDualQuadratic Ch11ViterboActualNativeDualAction Ch11ViterboActualLpCompactSymmetric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_viterbo_fenchel_dual_quadratic_upper (H : E→ℝ) (k : ℝ≥0)
    (s C : ℝ) (hA : 0<(k:ℝ)+2*s) (hLow : ∀x,s*‖x‖^2-C≤H x) (u : E) :
    actualViterboFenchelDual k H u≤C+1/(2*((k:ℝ)+2*s))*‖u‖^2 := by
  let A := (k:ℝ)+2*s
  have ha : 0<A := hA
  have hSup : (actualViterboFenchelValues k H u).Nonempty := range_nonempty _
  apply csSup_le hSup
  rintro _ ⟨x,rfl⟩
  have hYoung : ‖u‖*‖x‖-(A/2)*‖x‖^2≤1/(2*A)*‖u‖^2 := by
    apply (mul_le_mul_iff_left₀ (mul_pos (by norm_num : (0:ℝ)<2) ha)).mp
    have hE : (1/(2*A)*‖u‖^2)*(2*A)=‖u‖^2 := by field_simp [ha.ne']
    rw [hE]
    nlinarith only [sq_nonneg (‖u‖-A*‖x‖)]
  have hi := real_inner_le_norm u x
  have hl := hLow x
  change inner ℝ u x-(H x+((k:ℝ)/2)*‖x‖^2)≤C+1/(2*A)*‖u‖^2
  have hr : (A/2)*‖x‖^2=(s+(k:ℝ)/2)*‖x‖^2 := by dsimp [A]; ring
  rw [hr] at hYoung
  linarith only [hi,hl,hYoung]

variable [CompleteSpace E]

theorem actual_viterbo_native_dual_spectral_upper
    (J : E→L[ℝ]E) {L k : ℝ≥0} (hK : L<k)
    (T : ℝ) (hT : 0≤T) (H : E→ℝ) (p : E→E)
    (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (hL : LipschitzWith L p)
    (s C : ℝ) (hA : 0<(k:ℝ)+2*s) (hLow : ∀x,s*‖x‖^2-C≤H x)
    (u : ActualViterboLpForcing E T) :
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
    Ψ u≤ -(1/2:ℝ)*actualViterboLpPairing T (K u) u
      + C*T+1/(2*((k:ℝ)+2*s))*‖u‖^2 := by
  let A := (k:ℝ)+2*s
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let μ := actualViterboPeriodMeasure T
  let G := actualViterboFenchelDual k H
  let P := actualViterboShiftInverse hK p hL
  have hLP := actual_viterbo_shift_inverse_lipschitz hK p hL
  have hHG := actual_viterbo_fenchel_dual_hasFDerivAt hK H p hH hL
  have hI : Integrable (fun t=>G (u t)) μ :=
    actual_viterbo_integral_potential_integrable T G P hHG hLP u
  let B := 1/(2*A)
  have hIX : Integrable (fun t : ℝ=>B*‖u t‖^2) μ :=
    (actual_viterbo_Lp_forcing_square_integrable T u).const_mul B
  have hI0 : Integrable (fun _ : ℝ=>C) μ := integrable_const _
  have hInt := integral_mono_ae hI (hI0.add hIX) (Eventually.of_forall fun t=>
    actual_viterbo_fenchel_dual_quadratic_upper H k s C hA hLow (u t))
  have hμ : μ.real univ=T := by
    simp [μ,actualViterboPeriodMeasure,Measure.real,Measure.restrict_apply,Real.volume_Ioc,
      ENNReal.toReal_ofReal hT]
  change (∫ t,G (u t) ∂μ)≤∫ t,C+B*‖u t‖^2 ∂μ at hInt
  rw [integral_add hI0 hIX,integral_const,hμ,smul_eq_mul,integral_const_mul,
    ←actual_viterbo_Lp_sq_norm_eq_energy,mul_comm T C] at hInt
  change -(1/2:ℝ)*actualViterboLpPairing T (K u) u+(∫ t,G (u t) ∂μ)≤_
  linarith only [hInt]

theorem actual_viterbo_native_dual_nonpositive_on_positive_spectrum_side
    (J : E→L[ℝ]E) {L k : ℝ≥0} (hK : L<k)
    (T : ℝ) (hT : 0≤T) (H : E→ℝ) (p : E→E)
    (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x) (hL : LipschitzWith L p)
    (h0 : ∀x,0≤H x) (u : ActualViterboLpForcing E T)
    (hspec : (1/(k:ℝ))*‖u‖^2≤actualViterboLpPairing T
      (actualViterboLpEndomorphism J (k:ℝ) T hT u) u) :
    actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H) u≤0 := by
  have hk : 0<(k:ℝ) := (NNReal.coe_nonneg L).trans_lt (NNReal.coe_lt_coe.mpr hK)
  have hBound := actual_viterbo_native_dual_spectral_upper J hK T hT H p hH hL
    0 0 (by simpa only [mul_zero,add_zero] using hk) (fun x=>by simpa only [zero_mul,sub_zero] using h0 x) u
  dsimp only at hBound
  simp only [mul_zero,add_zero,zero_mul] at hBound
  have hk' : (k:ℝ)≠0 := hk.ne'
  have he : (1/(2*(k:ℝ)))*‖u‖^2=(1/2:ℝ)*((1/(k:ℝ))*‖u‖^2) := by field_simp [hk']
  rw [he] at hBound
  linarith only [hBound,hspec]

#print axioms actual_viterbo_native_dual_spectral_upper
#print axioms actual_viterbo_native_dual_nonpositive_on_positive_spectrum_side
end CannasHarness.Smooth.Ch11ViterboActualNativeSpectralSignBounds
