import CannasHarness.Chapter11HoferNativeFourthRootAngularControl
import CannasHarness.Chapter11HoferNativeLongitudinalMeanDrift

/-! A positive finite-energy end has actual additive angular
oscillation o(s^(3/4)) along the same late slices on which the
true horizontal and slow-cutoff energies vanish. Neither an
angular estimate nor a pointwise target gradient bound is input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2600000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel
local notation "ψ" => nativeFourthRoot

private theorem actual_unit_interval_mean_attained (f : ℝ→ℝ) (hC : Continuous f) :
    ∃ t∈Icc (0:ℝ) 1,f t=∫ v in (0:ℝ)..1,f v := by
  let I := Icc (0:ℝ) 1
  have hNe : I.Nonempty := ⟨0,⟨le_rfl,zero_le_one⟩⟩
  obtain ⟨lo,hlo,hLo⟩ := (isCompact_Icc : IsCompact I).exists_isMinOn hNe hC.continuousOn
  obtain ⟨hi,hhi,hHi⟩ := (isCompact_Icc : IsCompact I).exists_isMaxOn hNe hC.continuousOn
  have hFi := hC.intervalIntegrable (μ:=volume) (0:ℝ) 1
  have hL := intervalIntegral.integral_mono_on zero_le_one (intervalIntegrable_const (c:=f lo)) hFi
    (fun t ht=>hLo ht)
  have hR := intervalIntegral.integral_mono_on zero_le_one hFi (intervalIntegrable_const (c:=f hi))
    (fun t ht=>hHi ht)
  rw [intervalIntegral.integral_const,sub_zero,one_smul] at hL hR
  have hP : IsPreconnected (f '' I) := isPreconnected_Icc.image f hC.continuousOn
  exact hP.ordConnected.out ⟨lo,hlo,rfl⟩ ⟨hi,hhi,rfl⟩ ⟨hL,hR⟩

private theorem fourth_power_error_le (x y δ : ℝ) (hx : 0≤x) (hy : 0≤y) (hδ : 0≤δ)
    (h : |x-y|≤δ) :
    |x^4-y^4|≤4*δ*(y+δ)^3 := by
  have hX : x≤y+δ := by linarith [(le_abs_self (x-y)).trans h]
  have hY : y≤y+δ := le_add_of_nonneg_right hδ
  have hA : x+y≤2*(y+δ) := by linarith
  have hB : x^2+y^2≤2*(y+δ)^2 := by
    have h1 := (sq_le_sq₀ hx (add_nonneg hy hδ)).mpr hX
    have h2 := (sq_le_sq₀ hy (add_nonneg hy hδ)).mpr hY
    linarith
  have hSum : 0≤x+y := add_nonneg hx hy
  have hSq : 0≤x^2+y^2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  calc
    _=|x-y| * (x+y)*(x^2+y^2) := by
      rw [show x^4-y^4=(x-y)*(x+y)*(x^2+y^2) by ring,abs_mul,abs_mul,
        abs_of_nonneg hSum,abs_of_nonneg hSq]
    _≤(δ*(2*(y+δ)))*(2*(y+δ)^2) :=
      mul_le_mul (mul_le_mul h hA hSum hδ) hB hSq (by positivity)
    _=_ := by ring

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Actual additive angular oscillation around the true mean,
bounded using just the genuinely measured slow-cutoff slice. -/
theorem actual_hofer_angular_mean_difference_le_quantitative
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (s : ℝ) (hs : 0<s) (ha1 : ∀ t∈Icc (0:ℝ) 1,1≤F.a (s,t))
    (t : ℝ) (ht : t∈Icc (0:ℝ) 1) :
    let m := nativeHalfLongitudinalMean F.a s
    let δ := Real.sqrt ((nativeHalfSliceIntegral
      (actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun) s).toReal)
    1≤m ∧ |F.a (s,t)-m|≤4*δ*(ψ m+δ)^3 := by
  let m := nativeHalfLongitudinalMean F.a s
  let δ := Real.sqrt ((nativeHalfSliceIntegral
    (actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun) s).toReal)
  have hCont : Continuous (fun v : ℝ=>F.a (s,v)) :=
    F.smooth_a.continuousOn.comp_continuous (continuous_const.prodMk continuous_id)
      (fun _=>⟨hs,mem_univ _⟩)
  obtain ⟨u,hu,hU⟩ := actual_unit_interval_mean_attained _ hCont
  change F.a (s,u)=m at hU
  have hMean : 1≤m := hU ▸ ha1 u hu
  have hA := actual_hofer_fourthRoot_angular_oscillation_le_cutoff_slice α hα R hR J F hJ s hs ha1
    t u ht hu
  rw [hU] at hA
  have hB := fourth_power_error_le (ψ (F.a (s,t))) (ψ m) δ
    (nativeFourthRoot_nonneg _) (nativeFourthRoot_nonneg _) (Real.sqrt_nonneg _) hA
  rw [nativeFourthRoot_pow_four ((zero_le_one : (0:ℝ)≤1).trans (ha1 t ht)),
    nativeFourthRoot_pow_four ((zero_le_one : (0:ℝ)≤1).trans hMean)] at hB
  exact ⟨hMean,hB⟩

/-- A genuinely positive end with finite Hofer energy admits true
late horizontal/weighted-vanishing slices on which the *untransformed*
longitudinal coordinate has angular variations o(s^(3/4)) uniformly.
The mean growth is the true positive contact action. The real map
is not assumed to have an a priori oscillation or gradient bound. -/
theorem actual_finite_hofer_positive_end_angular_variation_littleO_three_quarters_on_late_slices
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t)) :
    ∃ (L : ℝ) (s : ℕ→ℝ),0<L ∧ (∀ n,0<s n) ∧ Tendsto s atTop atTop ∧
      Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      Tendsto (fun r : ℝ=>nativeHalfLongitudinalMean F.a r/r) atTop (𝓝 L) ∧
      Tendsto (fun n=>nativeHalfSliceIntegral (nativeHalfHorizontalDensity α R J F.u) (s n))
        atTop (𝓝 0) ∧
      Tendsto (fun n=>nativeHalfSliceIntegral
        (actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun) (s n)) atTop (𝓝 0) ∧
      TendstoUniformlyOn
        (fun n t=>(F.a (s n,t)-nativeHalfLongitudinalMean F.a (s n))/(ψ (s n))^3)
        (fun _ : ℝ=>0) atTop (Icc (0:ℝ) 1) := by
  obtain ⟨L,hL,hAction,hMean⟩ := actual_finite_hofer_escaping_end_mean_positive_linear_slope
    α hα R hR J F hJ hSeam hE (actual_hofer_uniform_positive_end_mean_escape F.a F.smooth_a hEscape)
  let W := actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun
  let H := nativeHalfHorizontalDensity α R J F.u
  obtain ⟨s,hs,hsn,hH,hW⟩ := (actual_finite_hofer_halfStrip_tails_and_common_slices
    α hα R hR J F nativePowerTailHoferCutoff hE).2.2.2.2
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hs.eventually (hEscape 1))
  let k : ℕ→ℕ := fun n=>N+n
  have hk : StrictMono k := fun _ _ h=>Nat.add_lt_add_left h N
  let r := s∘k
  let m := nativeHalfLongitudinalMean F.a
  let δ := fun n=>Real.sqrt ((nativeHalfSliceIntegral W (r n)).toReal)
  have hr0 (n : ℕ) : 0<r n := (Nat.cast_nonneg (k n)).trans_lt (hsn (k n))
  have hr : Tendsto r atTop atTop := hs.comp hk.tendsto_atTop
  have hrH : Tendsto (fun n=>nativeHalfSliceIntegral H (r n)) atTop (𝓝 0) := hH.comp hk.tendsto_atTop
  have hrW : Tendsto (fun n=>nativeHalfSliceIntegral W (r n)) atTop (𝓝 0) := hW.comp hk.tendsto_atTop
  have ha1 (n : ℕ) : ∀ t∈Icc (0:ℝ) 1,1≤F.a (r n,t) :=
    hN (k n) (by dsimp [k]; omega)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    have hReal : Tendsto (fun n=>(nativeHalfSliceIntegral W (r n)).toReal) atTop (𝓝 0) :=
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hrW
    have h := (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp hReal
    simpa only [Real.sqrt_zero,Function.comp_def] using h
  have hp : Tendsto (fun n=>ψ (r n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hr)
  have hrδ : Tendsto (fun n=>δ n/ψ (r n)) atTop (𝓝 0) := hδ.div_atTop hp
  have hm : Tendsto (fun n=>ψ (m (r n)/r n)) atTop (𝓝 (ψ L)) :=
    nativeFourthRoot_continuous.continuousAt.tendsto.comp (hMean.comp hr)
  let B := fun n=>4*δ n*(ψ (m (r n)/r n)+δ n/ψ (r n))^3
  have hB : Tendsto B atTop (𝓝 0) := by
    have h1 : Tendsto (fun n=>4*δ n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_const_nhds (x:=(4:ℝ))).mul hδ
    have h2 := h1.mul ((hm.add hrδ).pow 3)
    simpa only [zero_mul] using h2
  refine ⟨L,r,hL,hr0,hr,hAction,hMean,hrH,hrW,?_⟩
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [(tendsto_order.1 hB).2 ε hε] with n hn
  intro t ht
  rw [Real.dist_eq,zero_sub,abs_neg]
  have p0 : 0<ψ (r n) := nativeFourthRoot_pos (hr0 n)
  obtain ⟨hm1,hQ⟩ := actual_hofer_angular_mean_difference_le_quantitative
    α hα R hR J F hJ (r n) (hr0 n) (ha1 n) t ht
  change 1≤m (r n) at hm1
  change |F.a (r n,t)-m (r n)|≤4*δ n*(ψ (m (r n))+δ n)^3 at hQ
  have hEq : |(F.a (r n,t)-m (r n))/(ψ (r n))^3|≤B n := by
    rw [abs_div,abs_of_nonneg (pow_nonneg p0.le 3)]
    calc
      _≤(4*δ n*(ψ (m (r n))+δ n)^3)/(ψ (r n))^3 :=
        div_le_div_of_nonneg_right hQ (pow_nonneg p0.le 3)
      _=4*δ n*(((ψ (m (r n))+δ n)/ψ (r n))^3) := by rw [div_pow]; ring
      _=B n := by
        unfold B
        rw [add_div,←nativeFourthRoot_div ((zero_le_one : (0:ℝ)≤1).trans hm1)]
  exact hEq.trans_lt hn

#print axioms actual_hofer_angular_mean_difference_le_quantitative
#print axioms actual_finite_hofer_positive_end_angular_variation_littleO_three_quarters_on_late_slices
end CannasHarness.Smooth.Ch11HoferEnergy
