import CannasHarness.Chapter11HoferNativePulledBackReebVelocity

/-! Selected slices have vanishing genuinely pulled-back Reeb
velocity error, provided explicit uniform observation/coercivity
bounds on the contact direction and the Reeb direction. -/
set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory Manifold
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip Ch27NativeCompactFlow
local notation "P" => CylinderModel
variable {E M V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M] [T2Space M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
local notation "IE" => 𝓘(ℝ,E)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "IV" => 𝓘(ℝ,V)
local notation "IT" => ModelWithCorners.prod IE IR

def nativeObservedInverseReebRow (R : SmoothVectorField E M) (Φ : ActualNativeCompleteFlow R)
    (j : M→V) (u : P→M) (L s t : ℝ) : V := j (Φ.eval (u (s,t),-L*t))

omit [T2Space M] [CompleteSpace V] in
theorem native_observed_inverse_reeb_row_smooth
    (R : SmoothVectorField E M) (Φ : ActualNativeCompleteFlow R) (hΦ : ContMDiff IT IE ∞ Φ.eval)
    (j : M→V) (hj : ContMDiff IE IV ∞ j) (u : P→M)
    (hu : ContMDiffOn 𝓘(ℝ,P) IE ∞ u hoferOpenHalfPlane) (L s : ℝ) (hs : 0<s) :
    ContDiff ℝ ∞ (nativeObservedInverseReebRow R Φ j u L s) := by
  have hT : ContDiff ℝ ∞ (fun t : ℝ=>-L*t) := by fun_prop
  exact contMDiff_iff_contDiff.mp (hj.comp (hΦ.comp ((native_half_target_row_smooth u hu s hs).prodMk hT.contMDiff)))

/-- These are explicit coercivity and differential norm bounds on
the smooth observation, not assumed convergence/compactness of
a slice, nor a statement about arbitrary tangent-coordinate norms. -/
def NativeObservedReebEndBounds (α : Form E M 1) (R : SmoothVectorField E M)
    (J : M→E→E) (u : P→M) (Φ : ActualNativeCompleteFlow R) (j : M→V) : Prop :=
  ∀ L>0,∃ C≥0,∀ s>0,∀ t∈Icc (0:ℝ) 1,
    let p := u (s,t)
    let D : (E×ℝ)→L[ℝ]V := mfderiv IT IV (j∘Φ.eval) (p,-L*t)
    ‖D (native_half_angular_contact_error α R u s t,0)‖ ≤
        C*Real.sqrt (nativeHalfHorizontalDensity α R J u (s,t)) ∧
    ‖D ((show E from R.atPoint p),0)‖≤C

theorem actual_finite_hofer_native_observed_pulled_back_L1_error
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t))
    (Φ : ActualNativeCompleteFlow R) (hΦ : ContMDiff IT IE ∞ Φ.eval)
    (j : M→V) (hj : ContMDiff IE IV ∞ j)
    (hBounds : NativeObservedReebEndBounds α R J F.u Φ j) :
    ∃ (L : ℝ) (s : ℕ→ℝ),0<L ∧ (∀ n,0<s n) ∧ Tendsto s atTop atTop ∧
      Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      (Tendsto (fun n=>∫ t in (0:ℝ)..1,‖deriv (nativeObservedInverseReebRow R Φ j F.u L (s n)) t‖)
        atTop (𝓝 0)) ∧
      TendstoUniformlyOn
        (fun n t=>‖nativeObservedInverseReebRow R Φ j F.u L (s n) t-j (F.u (s n,0))‖)
        (fun _ : ℝ=>0) atTop (Icc (0:ℝ) 1) := by
  obtain ⟨L,s,hL,hs0,hs,hA,hVel,_,_,hHoriz⟩ :=
    actual_finite_hofer_periodic_end_selected_native_L1_velocity α hα R hR J F hJ hSeam hPer hE hEscape
  obtain ⟨C,hC,hB⟩ := hBounds L hL
  let H := nativeHalfHorizontalDensity α R J F.u
  let a := fun n t=>|nativeCylinderPartial F.a domainS (s n,t)-L|
  let b := fun n t=>Real.sqrt (H (s n,t))
  let γ := fun n=>nativeObservedInverseReebRow R Φ j F.u L (s n)
  have hHC : ContinuousOn H hoferOpenHalfPlane :=
    (native_cylinder_laplacian_smoothOn F.a F.smooth_a).continuousOn.congr
      (fun z hz=>(actual_hofer_longitudinal_poisson_eq_horizontal_density α hα R hR J F z hz).symm)
  have haC (n : ℕ) : Continuous (a n) :=
    (((nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainS).continuousOn.sub continuousOn_const).abs).comp_continuous (continuous_const.prodMk continuous_id) (fun t=>⟨hs0 n,mem_univ t⟩)
  have hbC (n : ℕ) : Continuous (b n) := Real.continuous_sqrt.comp (hHC.comp_continuous
    (continuous_const.prodMk continuous_id) (fun t=>⟨hs0 n,mem_univ t⟩))
  have hγD (n : ℕ) : ContDiff ℝ ∞ (γ n) :=
    native_observed_inverse_reeb_row_smooth R Φ hΦ j hj F.u F.smooth_u L (s n) (hs0 n)
  have hγC (n : ℕ) : Continuous (deriv (γ n)) := (hγD n).continuous_deriv (by simp)
  have hNorm (n : ℕ) (t : ℝ) (ht : t∈Icc (0:ℝ) 1) : ‖deriv (γ n) t‖≤C*(b n t+a n t) := by
    let p := F.u (s n,t)
    let X : E := R.atPoint p
    let D : (E×ℝ)→L[ℝ]V := mfderiv IT IV (j∘Φ.eval) (p,-L*t)
    let ξ := native_half_angular_contact_error α R F.u (s n) t
    let e := nativeCylinderPartial F.a domainS (s n,t)-L
    have hD : deriv (γ n) t=D (ξ,0)+e • D (X,0) :=
      (actual_hofer_inverse_flow_observation_velocity α R J F Φ hΦ j hj (s n) t L (hs0 n)).deriv
    have h1 : ‖D (ξ,0)‖≤C*b n t := (hB (s n) (hs0 n) t ht).1
    have h2 : ‖D (X,0)‖≤C := (hB (s n) (hs0 n) t ht).2
    rw [hD]
    calc
      _≤‖D (ξ,0)‖+‖e • D (X,0)‖:=norm_add_le _ _
      _≤C*b n t + |e| * C := by
        rw [norm_smul,Real.norm_eq_abs]
        exact add_le_add h1 (mul_le_mul_of_nonneg_left h2 (abs_nonneg _))
      _=_:=by change C*b n t+a n t*C=C*(b n t+a n t); ring
  let W := fun n=>∫ t in (0:ℝ)..1,‖deriv (γ n) t‖
  have hUpper (n : ℕ) : W n≤C*((∫ t in (0:ℝ)..1,b n t)+(∫ t in (0:ℝ)..1,a n t)) := by
    have h := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
      ((hγC n).norm.intervalIntegrable _ _) (((hbC n).add (haC n)).const_mul C |>.intervalIntegrable _ _)
      (hNorm n)
    rw [intervalIntegral.integral_const_mul] at h
    simp only [Pi.add_apply] at h
    rwa [intervalIntegral.integral_add ((hbC n).intervalIntegrable _ _)
      ((haC n).intervalIntegrable _ _)] at h
  have hUp : Tendsto (fun n=>C*((∫ t in (0:ℝ)..1,b n t)+(∫ t in (0:ℝ)..1,a n t))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n=>∫ t in (0:ℝ)..1,a n t) atTop (𝓝 0) := hVel
    have h2 : Tendsto (fun n=>∫ t in (0:ℝ)..1,b n t) atTop (𝓝 0) := hHoriz
    simpa only [add_zero,mul_zero] using (h2.add h1).const_mul C
  have hW : Tendsto W atTop (𝓝 0) := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUp
    (fun _=>intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _=>norm_nonneg _)) hUpper
  refine ⟨L,s,hL,hs0,hs,hA,hW,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.1 hW).2 ε hε] with n hn
  intro t ht
  have hStart : γ n 0=j (F.u (s n,0)) := by
    change j (Φ.eval (F.u (s n,0),-L*0))=_
    rw [mul_zero,Φ.zero]
  have hInt := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _=>((hγD n).differentiable (by simp) x).hasDerivAt)
    ((hγC n).intervalIntegrable (μ:=volume) (0:ℝ) t)
  have hNL := intervalIntegral.norm_integral_le_integral_norm (f:=deriv (γ n)) (μ:=volume) ht.1
  rw [hInt] at hNL
  have hMono := intervalIntegral.integral_mono_interval (μ:=volume)
    (le_refl (0:ℝ)) ht.1 ht.2 (Eventually.of_forall (fun _=>norm_nonneg _))
    ((hγC n).norm.intervalIntegrable _ _)
  have hD : ‖γ n t-γ n 0‖<ε := (hNL.trans hMono).trans_lt hn
  rw [hStart] at hD
  rw [Real.dist_eq,zero_sub,abs_neg,abs_of_nonneg (norm_nonneg _)]
  exact hD

#print axioms native_observed_inverse_reeb_row_smooth
#print axioms actual_finite_hofer_native_observed_pulled_back_L1_error
end CannasHarness.Smooth.Ch11HoferEnergy
