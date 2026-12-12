import CannasHarness.Chapter11HoferNativeCRFixedHessianOriginalEquation

/-! The original reflected map supplies the actual C¹ CR input; its
exact two target branches give the original weak coefficient
derivative. The Hessian chosen from the predetermined cutoff is
then used unchanged in the resulting original a.e. equation. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 25400000
set_option synthInstance.maxHeartbeats 1440000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_fixed_reflected_branch_gradient_bounds
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ 1 C (ball (0:W) r))
    (hf : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (p : P) (R : ℝ) (hRU : ball p R⊆U) (M N : NNReal)
    (hGrad : ∀ z∈ball p R,‖fderiv ℝ (nativeHoferEvenOddExtension v) z‖≤(N:ℝ))
    (hTarget : ∀ y∈ball (0:W) r,‖fderiv ℝ C y‖≤(M:ℝ)) :
    let f := nativeHoferEvenOddExtension v
    ∀ z∈ball p R,
      ‖fderiv ℝ (nativeHoferReflectionLeftBranch C f) z‖≤((M*N:NNReal):ℝ) ∧
      ‖fderiv ℝ (nativeHoferReflectionRightBranch C f) z‖≤((M*N:NNReal):ℝ) := by
  dsimp only
  let f := nativeHoferEvenOddExtension v
  intro z hz
  have hUF := hRU hz
  have hzF : DifferentiableAt ℝ f z :=
    ((hf z hUF).contDiffAt (hU.mem_nhds hUF)).differentiableAt one_ne_zero
  have hI : f z∈ball (0:W) r := hIm hUF
  have hKI : nativeHoferTargetConjugation (f z)∈ball (0:W) r := by
    rw [mem_ball_zero_iff,native_hofer_target_conjugation_norm_apply]
    exact mem_ball_zero_iff.mp hI
  have hD (w : W) (hw : w∈ball (0:W) r) : DifferentiableAt ℝ C w :=
    ((hC w hw).contDiffAt (isOpen_ball.mem_nhds hw)).differentiableAt one_ne_zero
  have h := (native_hofer_true_branch_derivative_estimates C f z hzF (hD _ hI) (hD _ hKI)).2.2
  rw [NNReal.coe_mul]
  exact ⟨h.1.trans (mul_le_mul (hTarget _ hI) (hGrad z hz) (norm_nonneg _) M.2),
    h.2.trans (mul_le_mul (hTarget _ hKI) (hGrad z hz) (norm_nonneg _) M.2)⟩

theorem actual_native_hofer_CR_pointwise_fixed_cutoff_supplies_original_Hessian
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hf : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (p : P) (hp₀ : p.1=0) (R ε b : ℝ) (hb : b<R) (hRU : ball p R⊆U)
    (χ : P→ℝ) (m s t M N D₂ : NNReal) (hχ : NativeHoferCRSharedCutoff p ε b χ m s t)
    (hCaps : NativeHoferCRFixedReflectedCoefficientCaps p R C v M N D₂)
    (hGrad : ∀ z∈ball p R,‖fderiv ℝ (nativeHoferEvenOddExtension v) z‖≤(N:ℝ))
    (hTarget : ∀ y∈ball (0:W) r,‖fderiv ℝ C y‖≤(M:ℝ))
    (hCR : ∀ z∈ball p R,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferCRSharedReflectedCoefficient C v z (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS)) :
    ∃ H : Fin 2→Fin 2→P→W,
      NativeHoferCRCommonOriginalHessian p ε C v H ∧
      ∀ᵐ z ∂(Measure.restrict ν (ball p ε)),H 0 1 z=H 1 0 z ∧
        ∀ j,H 1 j z-nativeHoferCRSharedReflectedCoefficient C v z (H 0 j z)=nativeHoferCRSharedOriginalForcing C v j z := by
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferCRSharedReflectedCoefficient C v
  let L := nativeHoferReflectionLeftBranch C f
  let J := nativeHoferReflectionRightBranch C f
  have hWeak := native_hofer_CR_fixed_window_constructs_true_vector_weak_Hessian
    p R ε b hb A f (hf.mono hRU) (M*N) N hCaps.op_lip hGrad hCaps.op_near hCR χ m s t hχ
  obtain ⟨H,hH,hSecond⟩ := hWeak.second_data
  have hS : ball p ε⊆ball p R := ball_subset_ball ((hχ.buffered.trans hb).le)
  have hGradBranch := native_hofer_CR_fixed_reflected_branch_gradient_bounds C v hU (hC.of_le (by simp))
    hf hIm p R hRU M N hGrad hTarget
  have hBr := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hf hIm
  have hA : ContinuousOn A (ball p ε) := hCaps.op_lip.continuousOn.mono hS
  have hAn (z : P) (hz : z∈ball p ε) : ‖A z‖≤((5/4:NNReal):ℝ) := by
    simpa only [NNReal.coe_div,NNReal.coe_ofNat] using hCaps.op_norm z (hS hz)
  have hEqL (z : P) (hz : z∈ball p ε) (hn : z.1≤0) : A z=L z := hBr.eqLeft ⟨hRU (hS hz),hn⟩
  have hEqR (z : P) (hz : z∈ball p ε) (hn : 0≤z.1) : A z=J z := hBr.eqRight ⟨hRU (hS hz),hn⟩
  have hActual := native_hofer_CR_fixed_branch_actual_same_Hessian_equations
    p ε hχ.radius_pos hp₀ A L J f H (M*N) (5/4) hA hAn
    (hBr.leftC1.mono (hS.trans hRU)) (hBr.rightC1.mono (hS.trans hRU)) hEqL hEqR
    (fun z hz=>hGradBranch z (hS hz)) (fun z hz=>hCR z (hS hz))
    hWeak.first_memLp hH hWeak.first_tests hSecond
  refine ⟨H,⟨hH,hSecond,fun i=>hActual.2.mono (fun _ hz=>hz.2.2 i)⟩,?_⟩
  exact hActual.2.mono (fun _ hz=>⟨hz.1,hz.2.1⟩)

#print axioms native_hofer_CR_fixed_reflected_branch_gradient_bounds
#print axioms actual_native_hofer_CR_pointwise_fixed_cutoff_supplies_original_Hessian
end CannasHarness.Smooth.Ch11HoferNativeBoundary
