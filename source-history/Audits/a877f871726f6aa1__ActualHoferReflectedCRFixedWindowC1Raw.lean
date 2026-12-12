import CannasHarness.Chapter11HoferNativeCRActualReflectedLimitEquation

/-! Literal test of the same original family, both operator columns,
the actual limiting derivative and the exact reflected CR operator.
Coefficient convergence is separate from the C¹ extraction. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Filter Metric
open scoped ContDiff Topology
open CannasHarness.Smooth.Ch11HoferNativeBoundary
namespace ActualHoferReflectedCRFixedWindowC1Raw
local notation "P" => ℝ×ℝ
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "O" => W→L[ℝ]W

theorem original_family_common_C1_subsequence_actual_real_boundary_and_optional_CR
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
    (hCR : ∀ k z,z∈ball p R→fderiv ℝ (nativeHoferEvenOddExtension (v k)) z (0,1)=
      nativeHoferCRSharedReflectedCoefficient (C k) (v k) z
        (fderiv ℝ (nativeHoferEvenOddExtension (v k)) z (1,0)))
    (b : ℝ)
    (hRange : ∀ k z,z∈closedBall p (R/128)→‖nativeHoferEvenOddExtension (v k) z‖≤b) :
    ∃ (φ : ℕ→ℕ) (g : P→W) (D : P→L), StrictMono φ ∧
      ContDiffOn ℝ 1 g (ball p (R/128)) ∧
      (∀ z∈closedBall p (R/128),‖g z‖≤b) ∧
      TendstoUniformlyOn (fun k=>nativeHoferEvenOddExtension (v (φ k))) g atTop (closedBall p (R/128)) ∧
      TendstoUniformlyOn (fun k=>fderiv ℝ (nativeHoferEvenOddExtension (v (φ k)))) D atTop
        (closedBall p (R/128)) ∧
      (∀ z∈ball p (R/128),HasFDerivAt g (D z) z) ∧
      (∀ z∈closedBall p (R/128),z.1=0→(g z).2=0) ∧
      EqOn (nativeHoferEvenOddExtension g) g (closedBall p (R/128)) ∧
      (b<r→∀ Clim : W→O,ContinuousOn Clim (ball (0:W) r)→
        TendstoUniformlyOn C Clim atTop (closedBall (0:W) b)→
        ∀ z∈ball p (R/128),fderiv ℝ g z (0,1)=
          nativeHoferCRSharedReflectedCoefficient Clim g z (fderiv ℝ g z (1,0))) := by
  let K := closedBall (0:W) b
  have hK (k : ℕ) : MapsTo (nativeHoferEvenOddExtension (v k)) (closedBall p (R/128)) K :=
    fun z hz=>mem_closedBall_zero_iff.mpr (hRange k z hz)
  have hS : closedBall p (R/128)⊆ball p R := closedBall_subset_ball (by linarith)
  obtain ⟨φ,g,D,h⟩ := actual_native_hofer_CR_pointwise_family_fixed_window_C1_extraction
    p hp₀ R hR C v hU hRU r hC hStd hTrace hf hIm M N D₂ hSize hGrad hTarget hCR K
      (isCompact_closedBall (0:W) b) hK
  obtain ⟨hReal,hParity⟩ := h.actual_reflection_and_real_trace hp₀ (fun k z hz=>hTrace k z (hRU (hS hz)))
  refine ⟨φ,g,D,h.strict_subsequence,h.c1,fun z hz=>mem_closedBall_zero_iff.mp (h.values_in_range hz),
    h.values_uniform,h.derivatives_uniform,h.has_derivative,hReal,hParity,?_⟩
  intro hb Clim hClim hConv
  exact h.original_CR_of_uniform_target_coefficients hp₀ hK C Clim isOpen_ball
    (closedBall_subset_ball hb) hClim hConv (fun k z hz=>hCR k z (hS (ball_subset_closedBall hz)))

#print axioms original_family_common_C1_subsequence_actual_real_boundary_and_optional_CR
end ActualHoferReflectedCRFixedWindowC1Raw
