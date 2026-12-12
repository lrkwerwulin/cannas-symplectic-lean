import CannasHarness.Chapter11ViterboActualSpectralContinuousTrace
import CannasHarness.Chapter11ViterboActualFenchelFlatPlateau
import CannasHarness.Chapter11ViterboActualNativeFiniteDimensionalReduction

/-! On a genuine neighborhood of zero in the finite spectral space,
the complementary minimizer is exactly zero, and the reduced
functional is the exact piecewise-defined Hamiltonian's quadratic.
The bound comes from actual L²-to-continuous representatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter MeasureTheory Module End
open scoped RealInnerProductSpace NNReal ENNReal

namespace CannasHarness.Smooth.Ch11ViterboActualReducedLocalQuadratic
open Ch11ViterboActualSpectralContinuousTrace Ch11ViterboActualFenchelFlatPlateau
open Ch11ViterboActualNativeFiniteDimensionalReduction Ch11ViterboPositiveSpectralSplit
open Ch11ViterboActualNativePositiveSpectralSplit Ch11ViterboActualNativeComplementMinimizer
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpCompactSymmetric Ch11ViterboActualLpDualQuadratic
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualFenchelHamiltonianCorrespondence Ch11ViterboActualLpIntegralPotential
open Ch11ViterboActualShiftedGradientInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [FiniteDimensional ℝ E]

theorem actual_viterbo_native_reduced_action_quadratic_in_flat_neighborhood
    (J : E→L[ℝ]E) (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hK : L<k) (T : ℝ) (hT : 0≤T)
    (hn : ∀a : ℤ,(a:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) {ε : ℝ} (he : 0<ε) (he' : ε<1/((k:ℝ)+(L:ℝ)))
    {r : ℝ} (hr : 0<r) (hFlat : ∀x,‖x‖≤r→H x=0 ∧ p x=0) :
    let X := ActualViterboLpForcing E T
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let G := viterboPositiveSpectralSpace K ε
    let W := actualViterboLpSpectralComplement T G
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
    ∀ m : G→W, (∀ g : G, ∀ w : W, Ψ ((g:X)+(m g:X))≤Ψ ((g:X)+(w:X))) →
      ∃ η : ℝ,0<η ∧ ∀ g : G,‖g‖≤η→m g=0 ∧
        Ψ ((g:X)+(m g:X))= -(1/2:ℝ)*actualViterboLpPairing T (K (g:X)) (g:X)+(1/(2*(k:ℝ)))*‖g‖^2 := by
  let X := ActualViterboLpForcing E T
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let G := viterboPositiveSpectralSpace K ε
  let W := actualViterboLpSpectralComplement T G
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
  dsimp only
  intro m hMin
  obtain ⟨U,_,hU⟩ := actual_viterbo_native_spectral_continuous_trace J hJ hJi (k:ℝ) T hT hn he
  have hk : 0<(k:ℝ) := (NNReal.coe_nonneg L).trans_lt (NNReal.coe_lt_coe.mpr hK)
  have hM : 0<‖U‖+1 := by positivity
  let η := (k:ℝ)*r/(‖U‖+1)
  refine ⟨η,div_pos (mul_pos hk hr) hM,?_⟩
  intro g hg
  have hAe : ∀ᵐ t ∂(actualViterboPeriodMeasure T),
      H (((k:ℝ)⁻¹)•(g:X) t)=0 ∧ p (((k:ℝ)⁻¹)•(g:X) t)=0 := by
    filter_upwards [hU g] with t ht
    apply hFlat
    rw [norm_smul,Real.norm_of_nonneg (inv_nonneg.mpr hk.le),←div_eq_inv_mul]
    apply (div_le_iff₀ hk).mpr
    calc
      _≤‖U‖*‖g‖ := ht
      _≤(‖U‖+1)*‖g‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
      _≤_ := by
        have hh := (le_div_iff₀ hM).mp hg
        rw [mul_comm (‖U‖+1) ‖g‖,mul_comm r (k:ℝ)]
        exact hh
  have hf := actual_viterbo_native_fenchel_flat_plateau J hK T hT H p hH hL (g:X) hAe
  let P := actualViterboShiftInverse hK p hL
  let N := actualViterboNativeLpGradient T P (actual_viterbo_shift_inverse_lipschitz hK p hL)
  let B := actualViterboLpPairingCLM (E:=E) T
  have hD : fderiv ℝ Ψ (g:X)=B (N (g:X)-K (g:X)) :=
    (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hK T hT hn H p hH hL (g:X)).fderiv
  have hKg : K (g:X)∈G :=
    (actual_viterbo_native_positive_spectral_split J hJ hJi (k:ℝ) T hT hn he).2.2.1 _ g.property
  have hNG : N (g:X)-K (g:X) ∈ G := by
    rw [show N (g:X)=((k:ℝ)⁻¹)•(g:X) from hf.1]
    exact G.sub_mem (G.smul_mem _ g.property) hKg
  have hOrth : (fderiv ℝ Ψ (g:X)) (m g:X)=0 := by
    rw [hD]
    exact (actual_viterbo_lp_spectral_complement_mem T G (m g:X)).mp (m g).property _ hNG
  have hS := actual_viterbo_native_dual_support_on_spectral_complement J hJ hJi hK T hT hn
    H p hH hL he (g:X) (m g:X) (m g).property
  change Ψ (g:X)+(fderiv ℝ Ψ (g:X)) (m g:X)+
    (1/(2*((k:ℝ)+(L:ℝ)))-ε/2)*‖(m g:X)‖^2 ≤ Ψ ((g:X)+(m g:X)) at hS
  rw [hOrth,add_zero] at hS
  have hB := hMin g 0
  simp only [Submodule.coe_zero,add_zero] at hB
  have hc : 0<1/(2*((k:ℝ)+(L:ℝ)))-ε/2 := actual_viterbo_complement_modulus_pos he'
  have hm : m g=0 := by
    by_contra hz
    have hz' : (m g:X)≠0 := fun hz'=>hz (Subtype.ext hz')
    have hh := mul_pos hc (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hz'))
    linarith only [hS,hB,hh]
  refine ⟨hm,?_⟩
  rw [hm,Submodule.coe_zero,add_zero]
  exact hf.2

#print axioms actual_viterbo_native_reduced_action_quadratic_in_flat_neighborhood
end CannasHarness.Smooth.Ch11ViterboActualReducedLocalQuadratic

