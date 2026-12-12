import CannasHarness.Chapter11HoferNativeFourthRootAngularControl
import CannasHarness.Chapter11HoferNativePeriodicEnvelope

/-! A row whose mean is above 16 and true weighted energy below 1
is everywhere above the fixed threshold 1. This is a sampled-row
conclusion only; the input curve need not escape uniformly. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4300000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "ψ" => nativeFourthRoot

/-- A last crossing of a given lower level exists before a higher
value, and the whole ensuing interval is above that level. -/
theorem native_real_last_level_interval {f : ℝ→ℝ} (hf : Continuous f)
    {x y c : ℝ} (hxy : x≤y) (hx : f x≤c) (hy : c<f y) :
    ∃ v∈Icc x y,f v=c ∧ ∀ t∈Icc v y,c≤f t := by
  let K := Icc x y ∩ f ⁻¹' {c}
  have hK : IsCompact K := isCompact_Icc.inter_right (isClosed_singleton.preimage hf)
  have hN : K.Nonempty := by
    obtain ⟨v,hv,he⟩ := intermediate_value_Icc hxy hf.continuousOn ⟨hx,hy.le⟩
    exact ⟨v,hv,he⟩
  obtain ⟨v,hv,hMax⟩ := hK.exists_isMaxOn hN continuous_id.continuousOn
  refine ⟨v,hv.1,hv.2,?_⟩
  intro t ht
  by_contra! hLt
  have hvEq : f v=c := hv.2
  have hVT : v<t := lt_of_le_of_ne ht.1 (fun he=>by rw [he] at hvEq; linarith)
  obtain ⟨w,hw,hW⟩ := intermediate_value_Icc ht.2 hf.continuousOn ⟨hLt.le,hy.le⟩
  have hb : w≤v := hMax ⟨⟨hv.1.1.trans (ht.1.trans hw.1),hw.2⟩,hW⟩
  exact (not_lt_of_ge hb) (hVT.trans_le hw.1)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Localized FTC across an actually positive subinterval. Other
angles in the row need not be positive. The upper bound uses the
same weighted energy of the whole original row. -/
theorem actual_hofer_fourthRoot_on_subinterval_le_half_one_add_row_energy
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (s x y : ℝ) (hs : 0<s) (hx : 0≤x) (hxy : x≤y) (hy : y≤1)
    (hP : ∀ t∈Icc x y,1≤F.a (s,t)) :
    |ψ (F.a (s,y))-ψ (F.a (s,x))| ≤
      ((nativeHalfSliceIntegral
        (actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun) s).toReal+1)/2 := by
  let a : ℝ→ℝ := fun t=>F.a (s,t)
  let g := ψ∘a
  let W := fun t=>actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun (s,t)
  let d : ℝ→ℝ := fun t=>nativeCylinderPartial F.a domainT (s,t)/
    (4*Real.sqrt (a t)*ψ (a t))
  have hA : Continuous a :=
    F.smooth_a.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun _=>⟨hs,mem_univ _⟩)
  have hDT : Continuous (fun t : ℝ=>nativeCylinderPartial F.a domainT (s,t)) :=
    (nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainT).continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _=>⟨hs,mem_univ _⟩)
  have hDC : ContinuousOn d (Icc x y) :=
    hDT.continuousOn.div ((continuousOn_const.mul (Real.continuous_sqrt.comp hA).continuousOn).mul
      (nativeFourthRoot_continuous.comp hA).continuousOn) (fun v hv=>by
        have hv0 : 0<a v := zero_lt_one.trans_le (hP v hv)
        exact (mul_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr hv0)) (nativeFourthRoot_pos hv0)).ne')
  have hD (v : ℝ) (hv : v∈Icc x y) : HasDerivAt g (d v) v := by
    have hz : (s,v)∈hoferOpenHalfPlane := ⟨hs,mem_univ _⟩
    have ha := (F.smooth_a (s,v) hz).contDiffAt (hoferOpenHalfPlane_isOpen.mem_nhds hz)
    have haT := (ha.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const v s).prodMk (hasDerivAt_id v))
    have h := (nativeFourthRoot_hasDerivAt (a v) (zero_lt_one.trans_le (hP v hv))).comp v haT
    have he : d v=(1/(4*Real.sqrt (a v)*ψ (a v)))*fderiv ℝ F.a (s,v) domainT := by
      dsimp only [d,nativeCylinderPartial]
      ring
    rw [he]
    exact h
  have hWC : Continuous W := actual_hofer_power_cutoff_density_continuous_on_positive_slice α hα R J F s hs
  have hWN (v : ℝ) : 0≤W v :=
    (actual_halfStrip_horizontal_and_cutoff_nonnegative α hα R hR J F hJ nativePowerTailHoferCutoff
      (s,v) ⟨hs,mem_univ _⟩).2
  let B : ℝ→ℝ := fun v=>(1/2:ℝ)*(W v+1)
  have hBC : Continuous B := (hWC.add continuous_const).const_mul _
  have hI : IntervalIntegrable d volume x y := hDC.intervalIntegrable_of_Icc hxy
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun v hv=>hD v (by rwa [←uIcc_of_le hxy])) hI
  have hL : (∫ v in x..y,‖d v‖)≤∫ v in x..y,B v :=
    intervalIntegral.integral_mono_on hxy hI.norm (hBC.intervalIntegrable _ _) (fun v hv=>by
      rw [Real.norm_eq_abs,←(hD v hv).deriv]
      have ht : |deriv g v|≤Real.sqrt (W v) :=
        Real.abs_le_sqrt (actual_hofer_fourthRoot_native_angular_derivative_sq_le_density
          α hα R hR J F hJ s v hs (hP v hv))
      apply ht.trans
      change Real.sqrt (W v)≤(1/2:ℝ)*(W v+1)
      nlinarith [sq_nonneg (Real.sqrt (W v)-1),Real.sq_sqrt (hWN v)])
  have hMono : (∫ v in x..y,B v)≤∫ v in (0:ℝ)..1,B v :=
    intervalIntegral.integral_mono_interval hx hxy hy
      (Eventually.of_forall (fun v=>mul_nonneg (by norm_num) (by linarith [hWN v])))
      (hBC.intervalIntegrable _ _)
  have hReal : (∫ v in (0:ℝ)..1,W v)=
      (nativeHalfSliceIntegral (actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun) s).toReal := by
    rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hWN) hWC.aestronglyMeasurable
  change |g y-g x|≤_
  rw [←hFTC]
  apply ((by simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (f:=d) hxy :
    |∫ v in x..y,d v|≤∫ v in x..y,‖d v‖).trans hL).trans
  refine hMono.trans_eq ?_
  dsimp only [B]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_add (hWC.intervalIntegrable _ _)
    intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,one_smul,hReal]
  ring

theorem actual_hofer_angular_row_one_le_of_large_mean_small_cutoff
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (s : ℝ) (hs : 0<s) (hM : 16<nativeHalfLongitudinalMean F.a s)
    (hW : (nativeHalfSliceIntegral
      (actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun) s).toReal<1) :
    ∀ t∈Icc (0:ℝ) 1,1≤F.a (s,t) := by
  let a : ℝ→ℝ := fun t=>F.a (s,t)
  have hC : Continuous a := F.smooth_a.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _=>⟨hs,mem_univ _⟩)
  obtain ⟨hi,hh,hHi,_⟩ := native_half_angular_maximum_realized F.a F.smooth_a s hs
  have hBig : 16<a hi := by
    change 16<F.a (s,hi)
    rw [hHi]
    exact hM.trans_le (native_half_longitudinal_mean_le_angular_max F.a F.smooth_a s hs)
  have hR2 : 2≤ψ (a hi) := by
    by_contra! hLt
    have hP : (ψ (a hi))^4<(2:ℝ)^4 :=
      pow_lt_pow_left₀ hLt (nativeFourthRoot_nonneg _) (by norm_num)
    rw [nativeFourthRoot_pow_four (by linarith)] at hP
    norm_num at hP
    linarith
  have hOne : ψ 1=1 := by simp [nativeFourthRoot]
  intro t ht
  by_contra! hBad
  have hE (x y : ℝ) (h0 : 0≤x) (hle : x≤y) (h1 : y≤1)
      (hP : ∀ u∈Icc x y,1≤a u) : |ψ (a y)-ψ (a x)|<1 := by
    have h := actual_hofer_fourthRoot_on_subinterval_le_half_one_add_row_energy
      α hα R hR J F hJ s x y hs h0 hle h1 hP
    exact h.trans_lt (by linarith)
  rcases le_total t hi with h | h
  · obtain ⟨v,hv,hV,hP⟩ := native_real_last_level_interval hC h hBad.le (by linarith : 1<a hi)
    have hX := hE v hi (ht.1.trans hv.1) hv.2 hh.2 hP
    rw [hV,hOne] at hX
    linarith [(le_abs_self (ψ (a hi)-1)).trans_lt hX]
  · let b := fun x : ℝ=>a (-x)
    have hBC : Continuous b := hC.comp continuous_neg
    have hLo : b (-t)≤1 := by simpa only [b,neg_neg] using hBad.le
    have hHigh : 1<b (-hi) := by simpa only [b,neg_neg] using (show 1<a hi by linarith)
    obtain ⟨v,hv,hV,hP⟩ := native_real_last_level_interval hBC (neg_le_neg h) hLo hHigh
    have hAbove (u : ℝ) (hu : u∈Icc hi (-v)) : 1≤a u := by
      have hU : -u∈Icc v (-hi) := ⟨by linarith [hu.2],neg_le_neg hu.1⟩
      have hB := hP (-u) hU
      simpa only [b,neg_neg] using hB
    have hX := hE hi (-v) hh.1 (by linarith [hv.2]) (by linarith [hv.1,ht.2]) hAbove
    change a (-v)=1 at hV
    rw [hV,hOne,abs_sub_comm] at hX
    linarith [(le_abs_self (ψ (a hi)-1)).trans_lt hX]

#print axioms native_real_last_level_interval
#print axioms actual_hofer_fourthRoot_on_subinterval_le_half_one_add_row_energy
#print axioms actual_hofer_angular_row_one_le_of_large_mean_small_cutoff
end CannasHarness.Smooth.Ch11HoferEnergy
