import CannasHarness.Chapter11ViterboNonlinearHomogeneousCompactness
import CannasHarness.Chapter11ViterboActualNativePalaisSmale

/-! Native L² Palais–Smale for a genuine nonlinear homogeneous
gradient at infinity. A nonzero limit equation at infinity is
kept explicit; it is not treated as a linear eigenvalue. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 380000
noncomputable section
open Set Function Filter Topology MeasureTheory Module
open scoped NNReal ENNReal RealInnerProductSpace

namespace CannasHarness.Smooth.Ch11ViterboActualNonlinearTailPalaisSmale
open Ch11ViterboNonlinearHomogeneousCompactness Ch11ViterboActualNativePalaisSmale
  Ch11ViterboActualNativeDualDerivativeLipschitz
  Ch11ViterboActualShiftedLpAsymptotic Ch11ViterboActualLpIntegralPotential
  Ch11ViterboActualLpEndomorphism
  Ch11ViterboActualPeriodicLpRepresentative Ch11ViterboActualSmoothPeriodicInverse
  Ch11ViterboActualNativeDualAction Ch11ViterboActualLpDualQuadratic
  Ch11ViterboActualFenchelConjugate Ch11ViterboActualFenchelHamiltonianCorrespondence
  Ch11ViterboActualContinuousHamiltonianCurve Ch11ViterboActualShiftedGradientInverse

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem actual_viterbo_native_lp_grad_homogeneous (T : ℝ)
    (q : E→E) {L : ℝ≥0} (hL : LipschitzWith L q)
    (hQ : ∀ a : ℝ,0<a→∀x,q (a•x)=a•q x)
    (a : ℝ) (ha : 0<a) (u : ActualViterboLpForcing E T) :
    actualViterboNativeLpGradient T q hL (a•u)=
      a•actualViterboNativeLpGradient T q hL u := by
  apply Lp.ext
  filter_upwards [actual_viterbo_native_Lp_gradient_ae T q hL (a•u),
    actual_viterbo_native_Lp_gradient_ae T q hL u,
    Lp.coeFn_smul a u,Lp.coeFn_smul a (actualViterboNativeLpGradient T q hL u)]
    with t hLft hRt hU hV
  rw [hLft,hV,hU,Pi.smul_apply,Pi.smul_apply,hRt,hQ a ha]

omit [InnerProductSpace ℝ E] in
theorem actual_viterbo_native_lp_grad_residual_uniform (T : ℝ) (hT : 0≤T)
    (p q : E→E) {L L' : ℝ≥0} (hp : LipschitzWith L p) (hq : LipschitzWith L' q)
    (B : ℝ) (hB : ∀x,‖p x-q x‖≤B) (u : ActualViterboLpForcing E T) :
    ‖actualViterboNativeLpGradient T p hp u-actualViterboNativeLpGradient T q hq u‖
      ≤B*Real.sqrt T := by
  let A := actualViterboNativeLpGradient T p hp u
  let D := actualViterboNativeLpGradient T q hq u
  let μ := actualViterboPeriodMeasure T
  have hPos : 0≤B := (norm_nonneg _).trans (hB 0)
  have hμ : μ.real univ=T := by
    simp [μ,actualViterboPeriodMeasure,Measure.real,Measure.restrict_apply,Real.volume_Ioc,
      ENNReal.toReal_ofReal hT]
  change ‖A-D‖≤B*Real.sqrt T
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hPos (Real.sqrt_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt hT,actual_viterbo_Lp_sq_norm_eq_energy]
  have hConst : (∫ _t : ℝ,B^2 ∂μ)=B^2*T := by rw [integral_const,hμ,smul_eq_mul,mul_comm]
  rw [←hConst]
  apply integral_mono_ae (actual_viterbo_Lp_forcing_square_integrable T (A-D)) (integrable_const _)
  filter_upwards [Lp.coeFn_sub A D,actual_viterbo_native_Lp_gradient_ae T p hp u,
    actual_viterbo_native_Lp_gradient_ae T q hq u] with t hSub hA hD
  rw [hSub,Pi.sub_apply,hA,hD]
  exact (sq_le_sq₀ (norm_nonneg _) hPos).mpr (hB (u t))

variable [CompleteSpace E] [FiniteDimensional ℝ E]

theorem actual_viterbo_fenchel_nonlinear_tail_palais_smale (J : E→L[ℝ]E)
    (hJ : ∀v,J (J v)=-v) (hJi : ∀v,‖J v‖=‖v‖)
    {L L' k : ℝ≥0} (hBk : L<k) (T : ℝ) (hT : 0≤T)
    (hnk : ∀ m : ℤ,(m:ℝ)*(2*Real.pi)≠(k:ℝ)*T)
    (H : E→ℝ) (p q : E→E) (hH : ∀x,HasFDerivAt H (innerSL ℝ (p x)) x)
    (hL : LipschitzWith L p) (hL' : LipschitzWith L' q)
    (hHom : ∀ (a : ℝ),0<a→∀x,q (a•x)=a•q x)
    (B : ℝ) (hB : ∀x,‖p x-q x‖≤B) :
    let X := ActualViterboLpForcing E T
    let K := actualViterboLpEndomorphism J (k:ℝ) T hT
    let Qtail := actualViterboNativeLpGradient T (actualViterboShiftedGrad k q)
      (actual_viterbo_shifted_grad_lipschitz k q hL')
    let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
    (∀ x : X,Qtail (K x)=x→x=0) →
    ∀ u : ℕ→X,Tendsto (fun n=>fderiv ℝ Ψ (u n)) atTop (𝓝 0) →
      ∃ x : X,∃ σ : ℕ→ℕ,StrictMono σ ∧ Tendsto (u∘σ) atTop (𝓝 x) ∧
        fderiv ℝ Ψ x=0 ∧
        ActualViterboHamiltonianCurve (fun v=>J (p v)) T (actualViterboPeriodicInverse J (k:ℝ) T x) := by
  let X := ActualViterboLpForcing E T
  let K := actualViterboLpEndomorphism J (k:ℝ) T hT
  let Ψ := actualViterboNativeDualAction J (k:ℝ) T hT (actualViterboFenchelDual k H)
  let Q := actualViterboNativeLpGradient T (actualViterboShiftedGrad k p)
    (actual_viterbo_shifted_grad_lipschitz k p hL)
  let F := actualViterboNativeLpGradient T (actualViterboShiftedGrad k q)
    (actual_viterbo_shifted_grad_lipschitz k q hL')
  let N := actualViterboNativeLpGradient T (actualViterboShiftInverse hBk p hL)
    (actual_viterbo_shift_inverse_lipschitz hBk p hL)
  have hD (x : X) : fderiv ℝ Ψ x=actualViterboLpPairingCLM T (N x-K x) :=
    (actual_viterbo_constructed_fenchel_dual_hasFDerivAt J hJ hJi hBk T hT hnk H p hH hL x).fderiv
  obtain ⟨hQN,hNQ⟩ := actual_viterbo_native_shift_gradients_left_inverse hBk T p hL
  have hQc : Continuous Q :=
    (actual_viterbo_native_Lp_gradient_lipschitz T _ (actual_viterbo_shifted_grad_lipschitz k p hL)).continuous
  have hFL := actual_viterbo_native_Lp_gradient_lipschitz T _ (actual_viterbo_shifted_grad_lipschitz k q hL')
  have hFH : ∀ a : ℝ,0<a→∀x : X,F (a•x)=a•F x := by
    intro a ha x
    apply actual_viterbo_native_lp_grad_homogeneous T _ _ _ a ha x
    intro b hb y
    unfold actualViterboShiftedGrad
    rw [hHom b hb,smul_add,smul_comm (k:ℝ) b]
  have hDev (x : X) : ‖Q x-F x‖≤B*Real.sqrt T := by
    apply actual_viterbo_native_lp_grad_residual_uniform T hT _ _ _ _ B _ x
    intro y
    unfold actualViterboShiftedGrad
    rw [add_sub_add_right_eq_sub]
    exact hB y
  intro X' K' F' Ψ' hNo u hu
  change ∀v : X,F (K v)=v→v=0 at hNo
  change Tendsto (fun n=>fderiv ℝ Ψ (u n)) atTop (𝓝 0) at hu
  have hRes : Tendsto (fun n=>N (u n)-K (u n)) atTop (𝓝 0) := by
    let A : X→L[ℝ](X→L[ℝ]ℝ) := actualViterboLpPairingCLM T
    have hI : Isometry (A : X→X→L[ℝ]ℝ) :=
      AddMonoidHomClass.isometry_of_norm A (actual_viterbo_pairing_isometry_norm T)
    apply hI.tendsto_nhds_iff.mpr
    change Tendsto (fun n=>A (N (u n)-K (u n))) atTop (𝓝 (A 0))
    rw [map_zero]
    have he : (fun n=>A (N (u n)-K (u n)))=(fun n=>fderiv ℝ Ψ (u n)) :=
      funext fun n=>(hD (u n)).symm
    rwa [he]
  obtain ⟨x,σ,hσ,hLim,hFix⟩ := viterbo_compact_nonlinear_residual_subsequence K
    (actual_viterbo_Lp_endomorphism_compact J (k:ℝ) T hT)
    Q N F hQN hNQ hQc hFL hFH hNo hDev u hRes
  have hc : fderiv ℝ Ψ x=0 := by rw [hD,hFix,sub_self,map_zero]
  exact ⟨x,σ,hσ,hLim,hc,actual_viterbo_constructed_fenchel_critical_to_hamiltonian
    J hJ hJi hBk T hT hnk H p hH hL x hc⟩

#print axioms actual_viterbo_fenchel_nonlinear_tail_palais_smale
end CannasHarness.Smooth.Ch11ViterboActualNonlinearTailPalaisSmale
