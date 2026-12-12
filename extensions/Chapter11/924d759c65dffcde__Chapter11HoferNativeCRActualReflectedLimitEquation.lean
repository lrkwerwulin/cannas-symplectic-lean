import CannasHarness.Chapter11HoferNativeCRPointwiseFamilyActualC1Extraction

/-! Real boundary values and true reflection parity survive on the given
closed square. The original CR operator passes to the actual limit only
with appropriate coefficient convergence; a fixed continuous target
coefficient is a separate special case. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14500000
set_option synthInstance.maxHeartbeats 1250000
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "O" => W→L[ℝ]W

theorem native_hofer_CR_source_mirror_in_fixed_closed_window
    (p : P) (hp : p.1=0) (γ : ℝ) :
    MapsTo nativeHoferSourceMirror (closedBall p γ) (closedBall p γ) := by
  intro z hz
  rw [mem_closedBall,dist_eq_norm] at hz ⊢
  rw [native_hofer_source_mirror_apply]
  change ‖(-z.1-p.1,z.2-p.2)‖≤γ
  change ‖(z.1-p.1,z.2-p.2)‖≤γ at hz
  simpa only [hp,sub_zero,Prod.norm_mk,norm_neg] using hz

theorem NativeHoferCRFixedWindowC1Limit.actual_reflection_and_real_trace
    {p : P} (hp : p.1=0) {γ : ℝ} {K : Set W} {N : NNReal}
    {v : ℕ→P→W} {φ : ℕ→ℕ} {g : P→W} {D : P→L}
    (h : NativeHoferCRFixedWindowC1Limit p γ K N (fun k=>nativeHoferEvenOddExtension (v k)) φ g D)
    (hTrace : ∀ k z,z∈closedBall p γ→z.1=0→(v k z).2=0) :
    (∀ z∈closedBall p γ,z.1=0→(g z).2=0) ∧
      EqOn (nativeHoferEvenOddExtension g) g (closedBall p γ) := by
  let S := closedBall p γ
  let f := fun k=>nativeHoferEvenOddExtension (v k)
  have hMir : MapsTo nativeHoferSourceMirror S S := native_hofer_CR_source_mirror_in_fixed_closed_window p hp γ
  have hTraceG (z : P) (hz : z∈S) (he : z.1=0) : (g z).2=0 := by
    have h₁ : Tendsto (fun n=>(f (φ n) z).2) atTop (𝓝 (g z).2) :=
      continuous_snd.continuousAt.tendsto.comp (h.values_uniform.tendsto_at hz)
    have h₂ : Tendsto (fun n=>(f (φ n) z).2) atTop (𝓝 (0:P)) := by
      apply tendsto_const_nhds.congr'
      exact Eventually.of_forall (fun n=>by
        change 0=(nativeHoferEvenOddExtension (v (φ n)) z).2
        rw [native_hofer_even_odd_left _ (le_of_eq he),hTrace (φ n) z hz he])
    exact tendsto_nhds_unique h₁ h₂
  have hParity (z : P) (hz : z∈S) : g (nativeHoferSourceMirror z)=nativeHoferTargetConjugation (g z) := by
    have h₁ : Tendsto (fun n=>f (φ n) (nativeHoferSourceMirror z)) atTop (𝓝 (g (nativeHoferSourceMirror z))) :=
      h.values_uniform.tendsto_at (hMir hz)
    have h₂ : Tendsto (fun n=>nativeHoferTargetConjugation (f (φ n) z)) atTop
        (𝓝 (nativeHoferTargetConjugation (g z))) :=
      nativeHoferTargetConjugation.continuous.continuousAt.tendsto.comp (h.values_uniform.tendsto_at hz)
    apply tendsto_nhds_unique h₁
    apply h₂.congr'
    exact Eventually.of_forall (fun n=>(native_hofer_even_odd_exact_parity (v (φ n)) hMir (hTrace (φ n)) hz).symm)
  refine ⟨hTraceG,?_⟩
  intro z hz
  by_cases he : z.1≤0
  · exact if_pos he
  · rw [nativeHoferEvenOddExtension,if_neg he,hParity z hz,native_hofer_target_conjugation_involutive]

private theorem native_hofer_CR_uniform_target_limit_at_moving_point
    (K : Set W) (C : ℕ→W→O) (Clim : W→O) (φ : ℕ→ℕ) (hφ : StrictMono φ)
    (hC : TendstoUniformlyOn C Clim atTop K)
    (x : ℕ→W) (y : W) (hx : ∀ n,x n∈K) (hxy : Tendsto x atTop (𝓝 y))
    (hy : ContinuousAt Clim y) :
    Tendsto (fun n=>C (φ n) (x n)) atTop (𝓝 (Clim y)) := by
  have ht : Tendsto (fun n=>Clim (x n)) atTop (𝓝 (Clim y)) := hy.tendsto.comp hxy
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hᵤ : ∀ᶠ n in atTop,∀ z∈K,dist (Clim z) (C (φ n) z)<ε/2 :=
    hφ.tendsto_atTop.eventually (Metric.tendstoUniformlyOn_iff.mp hC _ (half_pos hε))
  filter_upwards [hᵤ,Metric.tendsto_nhds.mp ht _ (half_pos hε)] with n hn hcn
  have hh : dist (C (φ n) (x n)) (Clim (x n))<ε/2 := by rw [dist_comm]; exact hn _ (hx n)
  calc
    dist (C (φ n) (x n)) (Clim y) ≤ dist (C (φ n) (x n)) (Clim (x n))+dist (Clim (x n)) (Clim y) :=
      dist_triangle _ _ _
    _<ε := by linarith

theorem NativeHoferCRFixedWindowC1Limit.original_CR_of_uniform_target_coefficients
    {p : P} (hp : p.1=0) {γ : ℝ} {K : Set W} {N : NNReal}
    {v : ℕ→P→W} {φ : ℕ→ℕ} {g : P→W} {D : P→L}
    (h : NativeHoferCRFixedWindowC1Limit p γ K N (fun k=>nativeHoferEvenOddExtension (v k)) φ g D)
    (hRange : ∀ k,MapsTo (nativeHoferEvenOddExtension (v k)) (closedBall p γ) K)
    (C : ℕ→W→O) (Clim : W→O) {V : Set W} (hV : IsOpen V) (hKV : K⊆V)
    (hClim : ContinuousOn Clim V) (hC : TendstoUniformlyOn C Clim atTop K)
    (hCR : ∀ k z,z∈ball p γ→fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainT=
      nativeHoferCRSharedReflectedCoefficient (C k) (v k) z
        (fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainS)) :
    ∀ z∈ball p γ,fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient Clim g z (fderiv ℝ g z domainS) := by
  let f := fun k=>nativeHoferEvenOddExtension (v k)
  let S := closedBall p γ
  have hOn (y : P) (hy : y∈S) (hy₀ : y.1≤0) :
      Tendsto (fun n=>C (φ n) (v (φ n) y)) atTop (𝓝 (Clim (g y))) := by
    have hCg := (hClim (g y) (hKV (h.values_in_range hy))).continuousAt (hV.mem_nhds (hKV (h.values_in_range hy)))
    have h₀ := native_hofer_CR_uniform_target_limit_at_moving_point K C Clim φ h.strict_subsequence hC
      (fun n=>f (φ n) y) (g y) (fun n=>hRange (φ n) hy) (h.values_uniform.tendsto_at hy) hCg
    have he (n : ℕ) : f (φ n) y=v (φ n) y := native_hofer_even_odd_left _ hy₀
    simpa only [he] using h₀
  intro z hz
  have hzS : z∈S := ball_subset_closedBall hz
  have hA : Tendsto (fun n=>nativeHoferCRSharedReflectedCoefficient (C (φ n)) (v (φ n)) z)
      atTop (𝓝 (nativeHoferCRSharedReflectedCoefficient Clim g z)) := by
    by_cases hz₀ : z.1≤0
    · simpa only [nativeHoferCRSharedReflectedCoefficient,nativeHoferVariableCoefficientExtension,if_pos hz₀]
        using hOn z hzS hz₀
    · let y := nativeHoferSourceMirror z
      have hy : y∈S := native_hofer_CR_source_mirror_in_fixed_closed_window p hp γ hzS
      have hy₀ : y.1≤0 := neg_nonpos.mpr (le_of_not_ge hz₀)
      have h₀ : Tendsto (fun n=>nativeHoferReflectedCoefficientLinear (C (φ n) (v (φ n) y)))
          atTop (𝓝 (nativeHoferReflectedCoefficientLinear (Clim (g y)))) :=
        (nativeHoferReflectedCoefficientLinear : O→L[ℝ]O).continuous.continuousAt.tendsto.comp (hOn y hy hy₀)
      simpa only [nativeHoferCRSharedReflectedCoefficient,nativeHoferVariableCoefficientExtension,if_neg hz₀,
        native_hofer_reflected_coefficient_linear_value,y] using h₀
  have hJ := h.derivatives_uniform.tendsto_at hzS
  have hM (e : P) : Tendsto (fun n=>fderiv ℝ (f (φ n)) z e) atTop (𝓝 (D z e)) :=
    (continuous_id.clm_apply continuous_const : Continuous (fun A : L=>A e)).continuousAt.tendsto.comp hJ
  have hEv : Continuous (fun q : O×W=>q.1 q.2) := continuous_fst.clm_apply continuous_snd
  have hR := hEv.continuousAt.tendsto.comp (hA.prodMk_nhds (hM domainS))
  have hh : D z domainT=nativeHoferCRSharedReflectedCoefficient Clim g z (D z domainS) :=
    tendsto_nhds_unique (hM domainT) (hR.congr' (Eventually.of_forall (fun n=>(hCR (φ n) z hz).symm)))
  simpa only [(h.has_derivative z hz).fderiv] using hh

theorem NativeHoferCRFixedWindowC1Limit.original_CR_of_fixed_target_coefficient
    {p : P} (hp : p.1=0) {γ : ℝ} {K : Set W} {N : NNReal}
    {v : ℕ→P→W} {φ : ℕ→ℕ} {g : P→W} {D : P→L}
    (h : NativeHoferCRFixedWindowC1Limit p γ K N (fun k=>nativeHoferEvenOddExtension (v k)) φ g D)
    (hRange : ∀ k,MapsTo (nativeHoferEvenOddExtension (v k)) (closedBall p γ) K)
    (C : W→O) {V : Set W} (hV : IsOpen V) (hKV : K⊆V) (hC : ContinuousOn C V)
    (hCR : ∀ k z,z∈ball p γ→fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainT=
      nativeHoferCRSharedReflectedCoefficient C (v k) z
        (fderiv ℝ (nativeHoferEvenOddExtension (v k)) z domainS)) :
    ∀ z∈ball p γ,fderiv ℝ g z domainT=nativeHoferCRSharedReflectedCoefficient C g z (fderiv ℝ g z domainS) := by
  have hU : TendstoUniformlyOn (fun _ : ℕ=>C) C atTop K := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    exact Eventually.of_forall (fun _ z _=>by simpa only [dist_self] using hε)
  exact h.original_CR_of_uniform_target_coefficients hp hRange (fun _=>C) C hV hKV hC hU hCR

#print axioms native_hofer_CR_source_mirror_in_fixed_closed_window
#print axioms NativeHoferCRFixedWindowC1Limit.actual_reflection_and_real_trace
#print axioms NativeHoferCRFixedWindowC1Limit.original_CR_of_uniform_target_coefficients
#print axioms NativeHoferCRFixedWindowC1Limit.original_CR_of_fixed_target_coefficient
end CannasHarness.Smooth.Ch11HoferNativeBoundary
