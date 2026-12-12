import CannasHarness.Chapter11HoferNativeCRFixedWindowActualC1Ascoli

/-! The actual given pointwise CR family supplies the modulus, rather
than assuming a common Hessian, a derivative modulus or a subsequence.
No Bishop family construction or singular chart is inferred. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "O" => W→L[ℝ]W

theorem actual_native_hofer_CR_pointwise_family_fixed_window_C1_extraction
    (p : P) (hp₀ : p.1=0) (R : ℝ) (hR : 0<R)
    (C : ℕ→W→O) (v : ℕ→P→W)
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
        (fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainS))
    (K : Set W) (hK : IsCompact K)
    (hRange : ∀ k,MapsTo (nativeHoferEvenOddExtension (v k)) (closedBall p (R/128)) K) :
    ∃ (φ : ℕ→ℕ) (g : P→W) (D : P→L),
      NativeHoferCRFixedWindowC1Limit p (R/128) K N
        (fun k=>nativeHoferEvenOddExtension (v k)) φ g D := by
  let ρ := R/2
  have hρ : 0<ρ := half_pos hR
  have hComp : ρ/64=R/128 := by dsimp [ρ]; ring
  have hClose : closedBall p (ρ/32)⊆U := (closedBall_subset_ball (by dsimp [ρ]; linarith)).trans hRU
  have hClose' : closedBall p (R/128)⊆ball p R := closedBall_subset_ball (by linarith)
  have hQ (k : ℕ) (i : Fin 2) :
      ContinuousOn (nativeHoferCRSharedFirstJet (v k) i) (closedBall p (ρ/32)) := by
    unfold nativeHoferCRSharedFirstJet nativeHoferCRWeakFirst
    exact (((hf k).continuousOn_fderiv_of_isOpen hU (by rfl)).mono hClose).clm_apply continuousOn_const
  obtain ⟨_χ₀,_χ₁,_χ₂,_m₀,_s₀,_t₀,_m₁,_s₁,_t₁,_m₂,_s₂,_t₂,_h₀,_h₁,_h₂,H,hH,hE⟩ :=
    actual_native_hofer_CR_original_pointwise_family_has_shared_Hessian_and_mixed_energy
      p hp₀ R hR C v hU hRU r hC hStd hTrace hf hIm M N D₂ hSize hGrad hTarget hCR
  obtain ⟨B,hB,hMod⟩ := native_hofer_CR_original_family_energy_supplies_closed_derivative_modulus
    p ρ hρ C v H _ _ hQ hH hE
  rw [hComp] at hMod
  exact native_hofer_CR_fixed_closed_window_actual_C1_subsequence p (R/128) _ hU (hClose'.trans hRU)
    hf K hK hRange N (fun k z hz=>hGrad k z (hClose' hz)) B hB hMod

theorem actual_native_hofer_CR_pointwise_family_chart_bound_C1_extraction
    (p : P) (hp₀ : p.1=0) (R : ℝ) (hR : 0<R)
    (C : ℕ→W→O) (v : ℕ→P→W)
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
    ∃ (φ : ℕ→ℕ) (g : P→W) (D : P→L),
      NativeHoferCRFixedWindowC1Limit p (R/128) (closedBall (0:W) r) N
        (fun k=>nativeHoferEvenOddExtension (v k)) φ g D := by
  refine actual_native_hofer_CR_pointwise_family_fixed_window_C1_extraction
    p hp₀ R hR C v hU hRU r hC hStd hTrace hf hIm M N D₂ hSize hGrad hTarget hCR _ (isCompact_closedBall (0:W) r) ?_
  intro k z hz
  have hS : closedBall p (R/128)⊆ball p R := closedBall_subset_ball (by linarith)
  exact ball_subset_closedBall (hIm k (hRU (hS hz)))

#print axioms actual_native_hofer_CR_pointwise_family_fixed_window_C1_extraction
#print axioms actual_native_hofer_CR_pointwise_family_chart_bound_C1_extraction
end CannasHarness.Smooth.Ch11HoferNativeBoundary
