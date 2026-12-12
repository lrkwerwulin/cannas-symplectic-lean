import CannasHarness.Chapter11HoferNativeCRKernelCommutatorIntegrated

/-! Apply the true kernel identity to both actual first partials
of the same reflected curve and to their one verified Hessian.
The weak tests are restricted to the same common ball; all actual
kernel equations hold only strictly inside their support buffer. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 16000000
set_option synthInstance.maxHeartbeats 830000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_native_hofer_reflected_CR_same_ball_interior_kernel_system
    (C : W→O) (v : P→W) {U : Set P} (hU : IsOpen U) {r : ℝ}
    (hC : ContDiffOn ℝ ∞ C (ball (0:W) r))
    (hStd : ∀ y∈ball (0:W) r,y.2=0→C y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ z∈U,z.1=0→(v z).2=0)
    (hF : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U)
    (hIm : MapsTo (nativeHoferEvenOddExtension v) U (ball (0:W) r))
    (hCR : ∀ z∈U,fderiv ℝ (nativeHoferEvenOddExtension v) z domainT=
      nativeHoferVariableCoefficientExtension (fun x=>C (v x)) z
        (fderiv ℝ (nativeHoferEvenOddExtension v) z domainS))
    (p : P) (hp : p∈U) (hp₀ : p.1=0) :
    let f := nativeHoferEvenOddExtension v
    let A := nativeHoferVariableCoefficientExtension (fun z=>C (v z))
    let Q := nativeHoferCRWeakFirst f
    let F (i : Fin 2) (z : P) :=
      nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis i) z (Q 0 z)
    ∃ ε>0,ball p ε⊆U ∧
      let μ := Measure.restrict ν (ball p ε)
      ∃ (H : Fin 2→Fin 2→P→W) (K : NNReal),
        LipschitzOnWith K A (ball p ε) ∧
        (∀ i,MemLp (Q i) 2 μ) ∧ (∀ i j,MemLp (H i j) 2 μ) ∧ (∀ i,MemLp (F i) 2 μ) ∧
        (∀ (i j : Fin 2) (φ : P→ℝ),ContDiff ℝ 1 φ→tsupport φ⊆ball p ε→
          NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j)) ∧
        ∀ (η : P→ℝ),ContDiff ℝ ∞ η→∀ ρ≥0,tsupport η⊆closedBall (0:P) ρ→
          let S (i : Fin 2) := nativeHoferCRLocalSmoothKernel p ε (Q i) η
          let R (i : Fin 2) := nativeHoferCRKernelResidualError p ε A (Q i) (F i) η
          (∀ i,ContDiff ℝ ∞ (S i)) ∧
          (∀ (i : Fin 2) (x : P),dist x p+ρ<ε→
            (∀ j,fderiv ℝ (S i) x (nativeHoferCRWeakAxis j)=nativeHoferCRLocalSmoothKernel p ε (H i j) η x) ∧
            R i x=nativeHoferCRLocalKernelCommutator p ε A (H i 0) η x ∧
            ‖R i x‖≤((K:ℝ)*ρ)*(∫ y,‖η (x-y)‖*‖H i 0 y‖ ∂μ)) ∧
          ∀ i,IntegrableOn (R i) (ball p (ε-ρ)) ν ∧
            (∫ x in ball p (ε-ρ),‖R i x‖ ∂ν)≤
              ((K:ℝ)*ρ)*(∫ y,‖H i 0 y‖ ∂μ)*(∫ y,‖η y‖ ∂ν) := by
  let f := nativeHoferEvenOddExtension v
  let A := nativeHoferVariableCoefficientExtension (fun x=>C (v x))
  let Q := nativeHoferCRWeakFirst f
  let F (i : Fin 2) (z : P) :=
    nativeHoferReflectedCoefficientWeakPartial C v (nativeHoferCRWeakAxis i) z (Q 0 z)
  obtain ⟨ε₀,hε₀,hU₀,H,hQ₀,hH₀,hFL₀,hT₀,hAE₀⟩ :=
    actual_native_hofer_reflected_CR_same_ball_L2_residual_ae C v hU hC hStd hTrace hF hIm hCR p hp hp₀
  have hBr := actual_native_hofer_reflected_coefficient_lipschitz C v hU hC hStd hTrace hF hIm
  obtain ⟨σ,hσ,K,_hσU,hLip,_hJ⟩ := hBr.commonLocalBound p hp
  let ε := min ε₀ σ
  have hε : 0<ε := lt_min hε₀ hσ
  have hE₀ : ball p ε⊆ball p ε₀ := ball_subset_ball (min_le_left ..)
  have hEσ : ball p ε⊆ball p σ := ball_subset_ball (min_le_right ..)
  have hA : LipschitzOnWith K A (ball p ε) := hLip.mono hEσ
  let μ := Measure.restrict ν (ball p ε)
  have hm := Measure.restrict_mono_set ν hE₀
  have hQ (i : Fin 2) : MemLp (Q i) 2 μ := (hQ₀ i).mono_measure hm
  have hH (i j : Fin 2) : MemLp (H i j) 2 μ := (hH₀ i j).mono_measure hm
  have hFL (i : Fin 2) : MemLp (F i) 2 μ := (hFL₀ i).mono_measure hm
  have hT (i j : Fin 2) (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hφS : tsupport φ⊆ball p ε) :
      NativeHoferCRWeakVectorTestIdentity μ (Q i) (H i j) φ (nativeHoferCRWeakAxis j) :=
    native_hofer_CR_weak_test_nested_restriction ν hE₀ (Q i) (H i j) φ _ hφS
      (hT₀ i j φ hφ (hφS.trans hE₀))
  have hAE (i : Fin 2) : ∀ᵐ y ∂μ,H i 1 y-A y (H i 0 y)=F i y :=
    (hAE₀.filter_mono (ae_mono hm)).mono fun _ h=>h.2.2 i
  refine ⟨ε,hε,hE₀.trans hU₀,H,K,hA,hQ,hH,hFL,hT,?_⟩
  intro η hη ρ hρ hηS
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall (0:P) ρ).of_isClosed_subset (isClosed_tsupport η) hηS
  have h₁ : ContDiff ℝ 1 η :=
    hη.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))
  refine ⟨fun i=>native_hofer_CR_kernel_smooth_of_L2 p ε (Q i) (hQ i) η hη hηc,?_,?_⟩
  · intro i x hx
    have h := native_hofer_CR_interior_same_coefficient_kernel_residual p ε A hA (Q i) (H i 0) (H i 1) (F i)
      (hQ i) (hH i 0) (hH i 1) (hFL i) (hT i 0) (hT i 1) (hAE i) η h₁ ρ hρ hηS x hx
    refine ⟨fun j=>native_hofer_CR_interior_weak_kernel_derivative p ε (Q i) (H i j)
      (hQ i) (nativeHoferCRWeakAxis j) (hT i j) η h₁ ρ hηS x hx,?_,h.2⟩
    change fderiv ℝ (nativeHoferCRLocalSmoothKernel p ε (Q i) η) x domainT-
      A x (fderiv ℝ (nativeHoferCRLocalSmoothKernel p ε (Q i) η) x domainS)-
      nativeHoferCRLocalSmoothKernel p ε (F i) η x=_
    rw [h.1,add_sub_cancel_left]
  · intro i
    exact native_hofer_CR_interior_same_coefficient_commutator_L1 p ε A hA (Q i) (H i 0) (H i 1) (F i)
      (hQ i) (hH i 0) (hH i 1) (hFL i) (hT i 0) (hT i 1) (hAE i) η hη ρ hρ hηS

#print axioms actual_native_hofer_reflected_CR_same_ball_interior_kernel_system
end CannasHarness.Smooth.Ch11HoferNativeBoundary
