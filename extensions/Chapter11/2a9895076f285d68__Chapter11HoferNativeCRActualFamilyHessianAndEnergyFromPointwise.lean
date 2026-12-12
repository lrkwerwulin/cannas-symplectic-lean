import CannasHarness.Chapter11HoferNativeCRFixedReflectedHessianFromPointwise

/-! The common Hessian input is now supplied by the original C¹ CR
family on a prescribed large window. Shared cutoff geometry is
chosen before the family member, including the first Hessian
construction. No compactness theorem is inferred. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24300000
set_option synthInstance.maxHeartbeats 1490000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem actual_native_hofer_CR_family_pointwise_supplies_common_original_Hessian
    {I : Type*} (p : P) (hp₀ : p.1=0) (R : ℝ) (hR : 0<R)
    (C : I→W→O) (v : I→P→W)
    {U : Set P} (hU : IsOpen U) (hRU : ball p R⊆U) (r : ℝ)
    (hC : ∀ k,ContDiffOn ℝ ∞ (C k) (ball (0:W) r))
    (hStd : ∀ k y,y∈ball (0:W) r→y.2=0→C k y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ k z,z∈U→z.1=0→(v k z).2=0)
    (hf : ∀ k,ContDiffOn ℝ 1 (nativeHoferEvenOddExtension (v k)) U)
    (hIm : ∀ k,MapsTo (nativeHoferEvenOddExtension (v k)) U (ball (0:W) r))
    (M N D₂ : NNReal) (hSize : (M:ℝ)*(N:ℝ)*R≤(1/4:ℝ))
    (hGrad : ∀ k z,z∈ball p R→‖fderiv ℝ (nativeHoferEvenOddExtension (v k)) z‖≤(N:ℝ))
    (hTarget : ∀ k (b : Bool) y,y∈ball (0:W) r→
      ‖fderiv ℝ (nativeHoferCRTargetSide (C k) b) y‖≤(M:ℝ) ∧
      ∀ w : W,‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide (C k) b)) y w‖≤(D₂:ℝ)*‖w‖)
    (hCR : ∀ k z,z∈ball p R→fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainT=
      nativeHoferCRSharedReflectedCoefficient (C k) (v k) z
        (fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainS)) :
    ∃ (χ : P→ℝ) (m s t : NNReal),NativeHoferCRSharedCutoff p (R/2) (3*R/4) χ m s t ∧
      ∃ H : I→Fin 2→Fin 2→P→W,∀ k,NativeHoferCRCommonOriginalHessian p (R/2) (C k) (v k) (H k) ∧
        ∀ᵐ z ∂(Measure.restrict ν (ball p (R/2))),H k 0 1 z=H k 1 0 z ∧
          ∀ j,H k 1 j z-nativeHoferCRSharedReflectedCoefficient (C k) (v k) z (H k 0 j z)=
            nativeHoferCRSharedOriginalForcing (C k) (v k) j z := by
  obtain ⟨χ,m,s,t,hχ⟩ :=
    native_hofer_CR_shared_cutoff_exists p (R/2) (3*R/4) (half_pos hR) (by linarith)
  have hF (k : I) : ∃ H : Fin 2→Fin 2→P→W,NativeHoferCRCommonOriginalHessian p (R/2) (C k) (v k) H ∧
      ∀ᵐ z ∂(Measure.restrict ν (ball p (R/2))),H 0 1 z=H 1 0 z ∧
        ∀ j,H 1 j z-nativeHoferCRSharedReflectedCoefficient (C k) (v k) z (H 0 j z)=
          nativeHoferCRSharedOriginalForcing (C k) (v k) j z := by
    have hCap := actual_native_hofer_CR_common_reflected_coefficient_bounds (C k) (v k)
      hU (hC k) (hStd k) (hTrace k) (hf k) (hIm k) p hp₀ R hR hRU M N D₂ hSize (hGrad k) (hTarget k)
    exact actual_native_hofer_CR_pointwise_fixed_cutoff_supplies_original_Hessian (C k) (v k)
      hU (hC k) (hStd k) (hTrace k) (hf k) (hIm k) p hp₀ R (R/2) (3*R/4) (by linarith) hRU
      χ m s t M N D₂ hχ hCap (hGrad k) (fun y hy=>(hTarget k false y hy).1) (hCR k)
  choose H hH using hF
  exact ⟨χ,m,s,t,hχ,H,hH⟩

theorem actual_native_hofer_CR_original_pointwise_family_has_shared_Hessian_and_mixed_energy
    {I : Type*} (p : P) (hp₀ : p.1=0) (R : ℝ) (hR : 0<R)
    (C : I→W→O) (v : I→P→W)
    {U : Set P} (hU : IsOpen U) (hRU : ball p R⊆U) (r : ℝ)
    (hC : ∀ k,ContDiffOn ℝ ∞ (C k) (ball (0:W) r))
    (hStd : ∀ k y,y∈ball (0:W) r→y.2=0→C k y=nativeHoferBoundaryStandardJ)
    (hTrace : ∀ k z,z∈U→z.1=0→(v k z).2=0)
    (hf : ∀ k,ContDiffOn ℝ 1 (nativeHoferEvenOddExtension (v k)) U)
    (hIm : ∀ k,MapsTo (nativeHoferEvenOddExtension (v k)) U (ball (0:W) r))
    (M N D₂ : NNReal) (hSize : (M:ℝ)*(N:ℝ)*R≤(1/4:ℝ))
    (hGrad : ∀ k z,z∈ball p R→‖fderiv ℝ (nativeHoferEvenOddExtension (v k)) z‖≤(N:ℝ))
    (hTarget : ∀ k (b : Bool) y,y∈ball (0:W) r→
      ‖fderiv ℝ (nativeHoferCRTargetSide (C k) b) y‖≤(M:ℝ) ∧
      ∀ w : W,‖fderiv ℝ (fderiv ℝ (nativeHoferCRTargetSide (C k) b)) y w‖≤(D₂:ℝ)*‖w‖)
    (hCR : ∀ k z,z∈ball p R→fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainT=
      nativeHoferCRSharedReflectedCoefficient (C k) (v k) z
        (fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainS)) :
    let ρ := R/2
    ∃ (χ₀ χ₁ χ₂ : P→ℝ) (m₀ s₀ t₀ m₁ s₁ t₁ m₂ s₂ t₂ : NNReal),
      NativeHoferCRSharedCutoff p ρ (3*R/4) χ₀ m₀ s₀ t₀ ∧
      NativeHoferCRSharedCutoff p (ρ/2) (3*ρ/4) χ₁ m₁ s₁ t₁ ∧
      NativeHoferCRSharedCutoff p (ρ/32) (ρ/16) χ₂ m₂ s₂ t₂ ∧
      ∃ H : I→Fin 2→Fin 2→P→W,
        (∀ k,NativeHoferCRCommonOriginalHessian p ρ (C k) (v k) (H k)) ∧
        NativeHoferCRActualFamilyEnergy p ρ H
          (nativeHoferCRSharedActualHessianCap ρ M N m₁ s₁ t₁)
          (nativeHoferCRSharedActualMixedCap ρ M N D₂ m₁ s₁ t₁ m₂ s₂ t₂) := by
  let ρ := R/2
  obtain ⟨χ₀,m₀,s₀,t₀,h₀,H,hH⟩ := actual_native_hofer_CR_family_pointwise_supplies_common_original_Hessian
    p hp₀ R hR C v hU hRU r hC hStd hTrace hf hIm M N D₂ hSize hGrad hTarget hCR
  have hs : ρ≤R := (half_lt_self hR).le
  have hSub : ball p ρ⊆ball p R := ball_subset_ball hs
  have hSize' : (M:ℝ)*(N:ℝ)*ρ≤(1/4:ℝ) :=
    (mul_le_mul_of_nonneg_left hs (mul_nonneg M.2 N.2)).trans hSize
  obtain ⟨χ₁,χ₂,m₁,s₁,t₁,m₂,s₂,t₂,h₁,h₂,hE⟩ :=
    actual_native_hofer_CR_common_target_caps_supply_family_energy p hp₀ ρ (half_pos hR)
      C v H hU (hSub.trans hRU) r hC hStd hTrace hf hIm M N D₂ hSize'
      (fun k z hz=>hGrad k z (hSub hz)) hTarget (fun k=>(hH k).1)
  exact ⟨χ₀,χ₁,χ₂,m₀,s₀,t₀,m₁,s₁,t₁,m₂,s₂,t₂,h₀,h₁,h₂,H,(fun k=>(hH k).1),hE⟩

#print axioms actual_native_hofer_CR_family_pointwise_supplies_common_original_Hessian
#print axioms actual_native_hofer_CR_original_pointwise_family_has_shared_Hessian_and_mixed_energy
end CannasHarness.Smooth.Ch11HoferNativeBoundary
