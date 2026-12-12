import CannasHarness.Chapter11ViterboCompactPalaisSmale
import CannasHarness.Chapter11ViterboActualPeriodicResolventNonresonance
import CannasHarness.Chapter11ViterboActualShiftedLpAsymptotic
import CannasHarness.Chapter11ViterboActualNativeDualDerivativeLipschitz

/-! Actual Palais–Smale compactness for the original signed L² dual
action with bounded deviation from a nonresonant slope at infinity.
Limits are critical on the original space; no boundedness or
compactness of a gradient-small sequence is presumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 350000
noncomputable section
open Set Function Filter Topology MeasureTheory Module End
open scoped NNReal ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualNativePalaisSmale
open Ch11ViterboCompactPalaisSmale Ch11ViterboActualPeriodicResolventNonresonance
open Ch11ViterboActualShiftedLpAsymptotic Ch11ViterboActualNativeDualDerivativeLipschitz
open Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualLpEndomorphism
open Ch11ViterboActualLpDualQuadratic Ch11ViterboActualLpIntegralPotential
open Ch11ViterboActualNativeDualAction Ch11ViterboActualFenchelConjugate
open Ch11ViterboActualShiftedGradientInverse Ch11ViterboActualFenchelHamiltonianCorrespondence
open Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualSmoothPeriodicInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_viterbo_pairing_isometry_norm (T : ℝ) (u : ActualViterboLpForcing E T) :
    ‖actualViterboLpPairingCLM T u‖=‖u‖ := by
  let B := actualViterboLpPairingCLM (E:=E) T
  have hlo : ‖B u‖≤‖u‖ :=
    (B u).opNorm_le_bound (norm_nonneg _) (actual_viterbo_Lp_pairing_norm_le T u)
  change ‖B u‖=‖u‖
  apply le_antisymm hlo
  by_cases h0 : u=0
  · rw [h0,norm_zero]
    exact norm_nonneg (B (0:ActualViterboLpForcing E T))
  have hu := norm_pos_iff.mpr h0
  have h := (B u).le_opNorm u
  change ‖actualViterboLpPairingCLM T u u‖≤‖B u‖*‖u‖ at h
  rw [actual_viterbo_Lp_pairing_CLM_eval,actual_viterbo_native_pairing_self,
    Real.norm_of_nonneg (sq_nonneg _),pow_two] at h
  exact (mul_le_mul_iff_left₀ hu).mp h

variable [CompleteSpace E] [FiniteDimensional ℝ E]

theorem actual_viterbo_fenchel_native_palais_smale (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hnk : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (ell B : ℝ) (hA : (k:ℝ)+ell≠0)
    (hnEll : ∀m : ℤ,(m:ℝ)*(2*Real.pi)≠ell*T) (hB : ∀x,‖p x-ell•x‖≤B) :
    let X := ActualViterboLpForcing E T
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
    ∀ u : ℕ→X,Tendsto (fun n=>fderiv ℝ Ψ (u n)) atTop (𝓝 0) →
      ∃ x : X,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 x) ∧
        fderiv ℝ Ψ x=0 ∧
        ActualViterboHamiltonianCurve (fun v=>J (p v)) T (actualViterboPeriodicInverse J (k:ℝ) T x) ∧
        ∀ b : ℝ,Tendsto (fun n=>Ψ (u n)) atTop (𝓝 b)→Ψ x=b := by
  let X := ActualViterboLpForcing E T
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
  let Q := actualViterboNativeLpGradient T (actualViterboShiftedGrad k p)
    (actual_viterbo_shifted_grad_lipschitz k p hL)
  let N := actualViterboNativeLpGradient T (actualViterboShiftInverse hBk p hL)
    (actual_viterbo_shift_inverse_lipschitz hBk p hL)
  let a := (k:ℝ)+ell
  let C := (‖a⁻¹‖*B)*Real.sqrt T
  have hD (u : X) : fderiv ℝ Ψ u=actualViterboLpPairingCLM T (N u-K u) :=
    (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hBk T hT hnk H p hH hL u).fderiv
  have hQN : LeftInverse Q N := (actual_viterbo_native_shift_gradients_left_inverse hBk T p hL).1
  have hNQ : RightInverse Q N := (actual_viterbo_native_shift_gradients_left_inverse hBk T p hL).2
  have hQ : Continuous Q :=
    (actual_viterbo_native_Lp_gradient_lipschitz T _ (actual_viterbo_shifted_grad_lipschitz k p hL)).continuous
  have hK : IsCompactOperator K := actual_viterbo_Lp_endomorphism_compact J (k:ℝ) T hT
  have hNo : ¬HasEigenvalue K.toLinearMap a⁻¹ :=
    actual_viterbo_period_shifted_slope_not_eigenvalue J hJ (k:ℝ) T ell hT hnk hnEll hA
  have hC (u : X) : ‖N u-a⁻¹•u‖≤C :=
    actual_viterbo_native_lp_shift_inverse_asymptotic hBk T hT p hL ell B hA hB u
  intro X' Ψ' u hu
  change Tendsto (fun n=>fderiv ℝ Ψ (u n)) atTop (𝓝 0) at hu
  have hRes : Tendsto (fun n=>N (u n)-K (u n)) atTop (𝓝 0) := by
    let A : X→L[ℝ](X→L[ℝ]ℝ) := actualViterboLpPairingCLM T
    have hI : Isometry (A : X→X→L[ℝ]ℝ) :=
      AddMonoidHomClass.isometry_of_norm A (actual_viterbo_pairing_isometry_norm T)
    apply hI.tendsto_nhds_iff.mpr
    change Tendsto (fun n=>A (N (u n)-K (u n))) atTop (𝓝 (A 0))
    rw [map_zero]
    have heq : (fun n=>A (N (u n)-K (u n)))=(fun n=>fderiv ℝ Ψ (u n)) :=
      funext fun n=>(hD (u n)).symm
    rwa [heq]
  obtain ⟨x,σ,hσ,ht,hKx⟩ :=
    viterbo_compact_asymptotic_residual_subsequence K hK (inv_ne_zero hA) hNo N Q hQN hNQ hQ hC u hRes
  have hc : fderiv ℝ Ψ x=0 := by rw [hD,hKx,sub_self,map_zero]
  refine ⟨x,σ,hσ,ht,hc,
    actual_viterbo_constructed_fenchel_critical_to_hamiltonian J hJ hJi hBk T hT hnk H p hH hL x hc,?_⟩
  intro b hb
  have hcont : ContinuousAt Ψ x :=
    (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hBk T hT hnk H p hH hL x).continuousAt
  exact tendsto_nhds_unique (hcont.tendsto.comp ht) (hb.comp hσ.tendsto_atTop)

#print axioms actual_viterbo_pairing_isometry_norm
#print axioms actual_viterbo_fenchel_native_palais_smale
end CannasHarness.Smooth.Ch11ViterboActualNativePalaisSmale
