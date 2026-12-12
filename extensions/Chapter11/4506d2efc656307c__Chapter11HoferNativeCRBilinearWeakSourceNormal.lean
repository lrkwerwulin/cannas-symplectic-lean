import CannasHarness.Chapter11HoferNativeCRBilinearSourceCalculus

/-! The genuine three-term weak derivative of a bilinear product of
the actual continuous first jets. The same pair of real convolutions
provides the uniform value limits and strong L² weak derivative limits. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25500000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "D" => W→L[ℝ]O
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_actual_bilinear_source_weak_normal_product
    (p : P) (ε γ : ℝ) (hγ : 0<γ) (hγε : γ<ε)
    (B : P→D) {U : Set P} (hU : IsOpen U) (hB : ContDiffOn ℝ 1 B U) (hBU : closedBall p γ⊆U)
    (q u : P→W) (hq : ContinuousOn q (closedBall p ε)) (hu : ContinuousOn u (closedBall p ε))
    (Hq Hu : Fin 2→P→W)
    (hqH : ∀ j,MemLp (Hq j) 2 (Measure.restrict ν (ball p ε)))
    (huH : ∀ j,MemLp (Hu j) 2 (Measure.restrict ν (ball p ε)))
    (hqT : ∀ (j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) q (Hq j) φ (nativeHoferCRWeakAxis j))
    (huT : ∀ (j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity (Measure.restrict ν (ball p ε)) u (Hu j) φ (nativeHoferCRWeakAxis j)) :
    let μ := Measure.restrict ν (ball p γ)
    let db := fun z=>fderiv ℝ B z domainS
    let F := nativeHoferCRBilinearSourceValue B q u
    let G := nativeHoferCRBilinearSourceDerivative B db q u (Hq 0) (Hu 0)
    MemLp F 2 μ ∧ MemLp G 2 μ ∧ ∀ φ : P→ℝ,ContDiff ℝ 1 φ→tsupport φ⊆ball p γ→
      NativeHoferCRWeakVectorTestIdentity μ F G φ domainS := by
  dsimp only
  obtain ⟨η⟩ := native_hofer_CR_exists_actual_concentrating_unit_kernels
  let S := ball p γ
  let T := closedBall p γ
  let μ := Measure.restrict ν S
  let db := fun z=>fderiv ℝ B z domainS
  let F := nativeHoferCRBilinearSourceValue B q u
  let G := nativeHoferCRBilinearSourceDerivative B db q u (Hq 0) (Hu 0)
  let qₙ := fun n=>nativeHoferCRLocalSmoothKernel p ε q (η.kernel n)
  let uₙ := fun n=>nativeHoferCRLocalSmoothKernel p ε u (η.kernel n)
  let X := fun n=>nativeHoferCRWeakFirst (qₙ n) 0
  let Y := fun n=>nativeHoferCRWeakFirst (uₙ n) 0
  let Fₙ := fun n=>nativeHoferCRBilinearSourceValue B (qₙ n) (uₙ n)
  let Gₙ := fun n=>nativeHoferCRBilinearSourceDerivative B db (qₙ n) (uₙ n) (X n) (Y n)
  have hqM := native_hofer_CR_closed_ball_continuous_memLp_two p ε q hq
  have huM := native_hofer_CR_closed_ball_continuous_memLp_two p ε u hu
  have hSub := Measure.restrict_mono_set ν (ball_subset_ball (x:=p) hγε.le)
  let aq := native_hofer_CR_weak_pair_actual_mollified_jets η p ε γ hγε q Hq hqM hqH hqT
  let au := native_hofer_CR_weak_pair_actual_mollified_jets η p ε γ hγε u Hu huM huH huT
  obtain ⟨dq,_hdq₀,hdq,hqClose⟩ := native_hofer_CR_true_interior_mollification_uniform η p ε γ hγ hγε q hq
  obtain ⟨du,_hdu₀,hdu,huClose⟩ := native_hofer_CR_true_interior_mollification_uniform η p ε γ hγ hγε u hu
  have hBc : ContinuousOn B T := hB.continuousOn.mono hBU
  have hDb : ContinuousOn db T :=
    ((hB.continuousOn_fderiv_of_isOpen hU le_rfl).mono hBU).clm_apply continuousOn_const
  have hBf : ContinuousOn (fun z=>(B z).flip) T :=
    (ContinuousLinearMap.flipₗᵢ ℝ W W W).continuous.comp_continuousOn hBc
  have hQ : ContinuousOn q T := hq.mono (closedBall_subset_closedBall hγε.le)
  have hU' : ContinuousOn u T := hu.mono (closedBall_subset_closedBall hγε.le)
  have hqₙ (n : ℕ) : Continuous (qₙ n) := (aq.smooth n).continuous
  have huₙ (n : ℕ) : Continuous (uₙ n) := (au.smooth n).continuous
  have hX (n : ℕ) : Continuous (X n) := (native_hofer_CR_smooth_actual_partial (qₙ n) (aq.smooth n) 0).continuous
  have hY (n : ℕ) : Continuous (Y n) := (native_hofer_CR_smooth_actual_partial (uₙ n) (au.smooth n) 0).continuous
  have hF' : NativeHoferCRLocalStrongL2 S Fₙ F :=
    native_hofer_CR_uniform_right_factor_bilinear_strong_L2 p γ B hBc u uₙ hU'
      (fun n=>(huₙ n).continuousOn) du hdu huClose qₙ q (hqM.mono_measure hSub) aq.value
  have hG1 : NativeHoferCRLocalStrongL2 S (fun n z=>db z (qₙ n z) (uₙ n z)) (fun z=>db z (q z) (u z)) :=
    native_hofer_CR_uniform_right_factor_bilinear_strong_L2 p γ db hDb u uₙ hU'
      (fun n=>(huₙ n).continuousOn) du hdu huClose qₙ q (hqM.mono_measure hSub) aq.value
  have hG2 : NativeHoferCRLocalStrongL2 S (fun n z=>B z (X n z) (uₙ n z)) (fun z=>B z (Hq 0 z) (u z)) :=
    native_hofer_CR_uniform_right_factor_bilinear_strong_L2 p γ B hBc u uₙ hU'
      (fun n=>(huₙ n).continuousOn) du hdu huClose X (Hq 0) ((hqH 0).mono_measure hSub) (aq.derivatives 0)
  have hG3 : NativeHoferCRLocalStrongL2 S (fun n z=>B z (qₙ n z) (Y n z)) (fun z=>B z (q z) (Hu 0 z)) :=
    native_hofer_CR_uniform_right_factor_bilinear_strong_L2 p γ (fun z=>(B z).flip)
      hBf q qₙ hQ (fun n=>(hqₙ n).continuousOn) dq hdq hqClose Y (Hu 0)
      ((huH 0).mono_measure hSub) (au.derivatives 0)
  have hG' : NativeHoferCRLocalStrongL2 S Gₙ G :=
    native_hofer_CR_strong_L2_add S _ _ _ _ (native_hofer_CR_strong_L2_add S _ _ _ _ hG1 hG2) hG3
  have hFn (n : ℕ) : ContDiffOn ℝ 1 (Fₙ n) U :=
    (hB.clm_apply ((aq.smooth n).of_le (by simp) |>.contDiffOn)).clm_apply
      ((au.smooth n).of_le (by simp) |>.contDiffOn)
  have mF (n : ℕ) : MemLp (Fₙ n) 2 μ :=
    native_hofer_CR_closed_ball_continuous_memLp_two p γ _ ((hFn n).continuousOn.mono hBU)
  have mG (n : ℕ) : MemLp (Gₙ n) 2 μ :=
    native_hofer_CR_closed_ball_continuous_memLp_two p γ _
      ((((hDb.clm_apply (hqₙ n).continuousOn).clm_apply (huₙ n).continuousOn).add
        ((hBc.clm_apply (hX n).continuousOn).clm_apply (huₙ n).continuousOn)).add
        ((hBc.clm_apply (hqₙ n).continuousOn).clm_apply (hY n).continuousOn))
  have hFM : MemLp F 2 μ := native_hofer_CR_local_L2_limit_memLp S Fₙ F hF' 0 (mF 0)
  have hGM : MemLp G 2 μ := native_hofer_CR_local_L2_limit_memLp S Gₙ G hG' 0 (mG 0)
  refine ⟨hFM,hGM,?_⟩
  intro φ hφ hφS
  let dφ := fun z=>fderiv ℝ φ z domainS
  have hdφC : Continuous dφ := native_hofer_CR_C1_partial_continuous φ hφ domainS
  have hdφS : tsupport dφ⊆S := (tsupport_fderiv_apply_subset ℝ domainS).trans hφS
  have hEq (n : ℕ) : (∫ z,φ z • Gₙ n z ∂μ)= -(∫ z,dφ z • Fₙ n z ∂μ) := by
    have hh := native_hofer_CR_locally_C1_ball_first_weak_test p γ hγ (Fₙ n) hU
      (hFn n) hBU φ hφ hφS domainS (Or.inl rfl)
    have hDer : (fun z=>φ z • fderiv ℝ (Fₙ n) z domainS)=ᵐ[μ]fun z=>φ z • Gₙ n z := by
      filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=γ))] with z hz
      have hzU := hBU (ball_subset_closedBall hz)
      have hBd : DifferentiableAt ℝ B z := ((hB z hzU).contDiffAt (hU.mem_nhds hzU)).differentiableAt one_ne_zero
      exact congrArg (fun v : W=>φ z • v) (native_hofer_CR_true_bilinear_source_derivative B (qₙ n) (uₙ n) z domainS hBd
        ((aq.smooth n).differentiable (by simp) z) ((au.smooth n).differentiable (by simp) z))
    exact (integral_congr_ae hDer).symm.trans hh.2.2
  have hR := native_hofer_CR_strong_L2_vector_test_integral_tendsto p γ dφ hdφC hdφS Fₙ F hFM hF'
  have hL := native_hofer_CR_strong_L2_vector_test_integral_tendsto p γ φ hφ.continuous hφS Gₙ G hGM hG'
  refine ⟨native_hofer_CR_ball_test_smul_L2_field_integrable p γ φ hφ.continuous hφS G hGM,
    native_hofer_CR_ball_test_smul_L2_field_integrable p γ dφ hdφC hdφS F hFM,?_⟩
  exact tendsto_nhds_unique hL (hR.neg.congr (fun n=>(hEq n).symm))

#print axioms native_hofer_CR_actual_bilinear_source_weak_normal_product
end CannasHarness.Smooth.Ch11HoferNativeBoundary
