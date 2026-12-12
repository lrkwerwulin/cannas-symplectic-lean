import CannasHarness.Chapter11HoferNativeSampledRowPositiveThreshold
import CannasHarness.Chapter11HoferNativeAffineUpperBarrier

/-! Vanishing signed action gives a fixed longitudinal mean. A
slow-cutoff weighted slice then cannot cross from any fixed
level above the mean to an arbitrarily high angular point.
Its bounded sampled maxima give a zero-slope affine barrier. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4950000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Function Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel
local notation "ψ" => nativeFourthRoot
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A genuinely weighted-small row with mean below c has its
actual maximum bounded by (c^(1/4)+1)^4. The height need not be
bounded below, and c is not the fixed threshold 1. -/
theorem actual_hofer_row_max_le_of_mean_bound_small_weight
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (s c : ℝ) (hs : 0<s) (hc : 1≤c) (hm : nativeHalfLongitudinalMean F.a s≤c)
    (hW : (nativeHalfSliceIntegral
      (actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun) s).toReal<1) :
    nativeHalfAngularMaximum F.a s≤(ψ c+1)^4 := by
  let a := fun t : ℝ=>F.a (s,t)
  have hC : Continuous a := F.smooth_a.continuousOn.comp_continuous
    (continuous_const.prodMk continuous_id) (fun _=>⟨hs,mem_univ _⟩)
  by_contra! hHigh
  obtain ⟨hi,hhi,hHi,_⟩ := native_half_angular_maximum_realized F.a F.smooth_a s hs
  have hBig : (ψ c+1)^4<a hi := by
    change _<F.a (s,hi)
    rwa [hHi]
  have hc0 : 0≤c := zero_le_one.trans hc
  have hleC : c≤(ψ c+1)^4 := by
    calc
      _=(ψ c)^4 := (nativeFourthRoot_pow_four hc0).symm
      _≤_ := pow_le_pow_left₀ (nativeFourthRoot_nonneg c) (le_add_of_nonneg_right zero_le_one) 4
  have hci : c<a hi := hleC.trans_lt hBig
  have hGap : ψ c+1<ψ (a hi) := by
    by_contra! h
    have hp := pow_le_pow_left₀ (nativeFourthRoot_nonneg (a hi)) h 4
    rw [nativeFourthRoot_pow_four (hc0.trans hci.le)] at hp
    exact (not_lt_of_ge hp) hBig
  obtain ⟨lo,hlo,hMin⟩ := (isCompact_Icc : IsCompact (Icc (0:ℝ) 1)).exists_isMinOn
    ⟨0,⟨le_rfl,zero_le_one⟩⟩ hC.continuousOn
  have hLo : a lo≤c := by
    have hh := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one
      (intervalIntegrable_const (c:=a lo)) (hC.intervalIntegrable _ _) (fun t ht=>hMin ht)
    rw [intervalIntegral.integral_const,sub_zero,one_smul] at hh
    exact hh.trans hm
  have hE (x y : ℝ) (h0 : 0≤x) (hle : x≤y) (h1 : y≤1)
      (hP : ∀ t∈Icc x y,c≤a t) : |ψ (a y)-ψ (a x)|<1 := by
    have h := actual_hofer_fourthRoot_on_subinterval_le_half_one_add_row_energy
      α hα R hR J F hJ s x y hs h0 hle h1 (fun t ht=>hc.trans (hP t ht))
    exact h.trans_lt (by linarith)
  rcases le_total lo hi with h | h
  · obtain ⟨v,hv,hV,hP⟩ := native_real_last_level_interval hC h hLo hci
    have hh := hE v hi (hlo.1.trans hv.1) hv.2 hhi.2 hP
    rw [hV] at hh
    linarith [(le_abs_self (ψ (a hi)-ψ c)).trans_lt hh]
  · let b := fun t : ℝ=>a (-t)
    have hBC : Continuous b := hC.comp continuous_neg
    have hLo' : b (-lo)≤c := by simpa only [b,neg_neg] using hLo
    have hHi' : c<b (-hi) := by simpa only [b,neg_neg] using hci
    obtain ⟨v,hv,hV,hP⟩ := native_real_last_level_interval hBC (neg_le_neg h) hLo' hHi'
    have haV (t : ℝ) (ht : t∈Icc hi (-v)) : c≤a t := by
      have hT : -t∈Icc v (-hi) := ⟨by linarith [ht.2],neg_le_neg ht.1⟩
      simpa only [b,neg_neg] using hP (-t) hT
    have hh := hE hi (-v) hhi.1 (by linarith [hv.2]) (by linarith [hv.1,hlo.2]) haV
    change a (-v)=c at hV
    rw [hV,abs_sub_comm] at hh
    linarith [(le_abs_self (ψ (a hi)-ψ c)).trans_lt hh]

private theorem native_zero_action_mean_eq
    (α : Form E M 1) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeHalfStripCRMap α R J) (hA : ∀ s>0,nativeHalfSliceAction α F.u s=0)
    (r s : ℝ) (hr : 0<r) (hs : r≤s) :
    nativeHalfLongitudinalMean F.a s=nativeHalfLongitudinalMean F.a r := by
  have h := (actual_hofer_halfStrip_longitudinal_gain_and_action_integrable α R J F r s hr hs).2
  have h0 : (∫ x in r..s,nativeHalfSliceAction α F.u x)=∫ _ in r..s,(0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hs] at hx
    exact hA x (hr.trans_le hx.1)
  rw [h0,intervalIntegral.integral_zero] at h
  exact sub_eq_zero.mp h

/-- A genuine finite-energy periodic outer end with identically
zero signed action has an upper-bound on its original height.
This does not assume any global oscillation or gradient control. -/
theorem actual_finite_hofer_zero_action_half_cylinder_upper_height
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hA : ∀ s>0,nativeHalfSliceAction α F.u s=0) :
    ∀ s≥1,∀ t : ℝ,F.a (s,t)≤nativeHalfAngularMaximum F.a 1 := by
  let m := nativeHalfLongitudinalMean F.a 1
  let c := max (1:ℝ) m
  let C := (ψ c+1)^4
  let B := nativeHalfAngularMaximum F.a
  have hM (s : ℝ) (hs : 0<s) : nativeHalfLongitudinalMean F.a s=m := by
    rcases le_total s 1 with h | h
    · exact (native_zero_action_mean_eq α R J F hA s 1 hs h).symm
    · exact native_zero_action_mean_eq α R J F hA 1 s zero_lt_one h
  let W := actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun
  obtain ⟨s,hs,hsn,_,hW⟩ := (actual_finite_hofer_halfStrip_tails_and_common_slices
    α hα R hR J F nativePowerTailHoferCutoff hE).2.2.2.2
  have hs0 (n : ℕ) : 0<s n := (Nat.cast_nonneg n).trans_lt (hsn n)
  have hSW : Tendsto (fun n=>(nativeHalfSliceIntegral W (s n)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hW
  have hLow : Tendsto (fun n=>m/s n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have hHigh : Tendsto (fun n=>C/s n) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hs
  have hB : Tendsto (fun n=>B (s n)/s n) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh (Eventually.of_forall (fun n=>?_)) ?_
    · apply div_le_div_of_nonneg_right _ (hs0 n).le
      rw [←hM (s n) (hs0 n)]
      exact native_half_longitudinal_mean_le_angular_max F.a F.smooth_a (s n) (hs0 n)
    · filter_upwards [(tendsto_order.1 hSW).2 1 zero_lt_one] with n hn
      apply div_le_div_of_nonneg_right _ (hs0 n).le
      apply actual_hofer_row_max_le_of_mean_bound_small_weight α hα R hR J F hJ (s n) c (hs0 n) (le_max_left _ _)
      · rw [hM (s n) (hs0 n)]
        exact le_max_right _ _
      · exact hn
  have hh := (native_periodic_subharmonic_angular_maximum_linear_barrier F.a F.smooth_a hPer
    (actual_hofer_longitudinal_laplacian_nonnegative α hα R hR J F hJ) 0 s hs0 hs hB).2 1 zero_lt_one
  simpa only [zero_mul,add_zero] using hh

#print axioms actual_hofer_row_max_le_of_mean_bound_small_weight
#print axioms actual_finite_hofer_zero_action_half_cylinder_upper_height
end CannasHarness.Smooth.Ch11HoferEnergy
