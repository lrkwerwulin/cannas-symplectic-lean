import CannasHarness.Chapter11HoferNativeSampledRowPositiveThreshold
import CannasHarness.Chapter11HoferNativeAffineUpperBarrier

/-! Start from positive signed contact action on one true row,
not uniform escape. A positive mean slope forces large means.
The existing finite cutoff energy supplies good rows, on which
the localized crossing argument makes the quarter-root estimates
legitimate. Sampled maximum slope gives a global upper barrier. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4400000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel
local notation "ψ" => nativeFourthRoot
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Positive signed action at one true row gives a positive limit
and an angular affine upper barrier, without a lower bound on all
the late rows. -/
theorem actual_finite_hofer_one_positive_action_row_affine_upper_barrier
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (r₀ : ℝ) (hr₀ : 0<r₀) (hPos : 0<nativeHalfSliceAction α F.u r₀) :
    ∃ L : ℝ,nativeHalfSliceAction α F.u r₀≤L ∧
      Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      Tendsto (fun s : ℝ=>nativeHalfLongitudinalMean F.a s/s) atTop (𝓝 L) ∧
      AntitoneOn (fun s : ℝ=>nativeHalfAngularMaximum F.a s-L*s) (Ioi (0:ℝ)) ∧
      ∀ r>0,∀ s≥r,∀ t : ℝ,F.a (s,t)≤nativeHalfAngularMaximum F.a r+L*(s-r) := by
  obtain ⟨L,hAct,_,_,hBound⟩ := actual_finite_hofer_halfStrip_action_limit α hα R hR J F hJ hSeam hE
  obtain ⟨L',hAct',hSlope,_,_⟩ := actual_finite_hofer_mean_drift_and_tail_loss α hα R hR J F hJ hSeam hE
  have hSame := tendsto_nhds_unique hAct' hAct
  subst L'
  have hL₀ := hBound r₀ hr₀
  have hL : 0<L := hPos.trans_le hL₀
  let m := nativeHalfLongitudinalMean F.a
  let B := nativeHalfAngularMaximum F.a
  have hMInf : Tendsto m atTop atTop := by
    have hLower : (fun s : ℝ=>(L/2)*s)≤ᶠ[atTop] m := by
      filter_upwards [eventually_gt_atTop (0:ℝ),(tendsto_order.1 hSlope).1 (L/2) (by linarith)]
        with s hs h
      exact (le_div_iff₀ hs).mp h.le
    exact tendsto_atTop_mono' atTop hLower (tendsto_id.const_mul_atTop (by linarith : 0<L/2))
  let W := actualHoferDensity α F.u F.a nativePowerTailHoferCutoff.toFun
  obtain ⟨s,hs,hsn,_,hW⟩ := (actual_finite_hofer_halfStrip_tails_and_common_slices
    α hα R hR J F nativePowerTailHoferCutoff hE).2.2.2.2
  have hs0 (n : ℕ) : 0<s n := (Nat.cast_nonneg n).trans_lt (hsn n)
  have hSW : Tendsto (fun n=>(nativeHalfSliceIntegral W (s n)).toReal) atTop (𝓝 0) :=
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hW
  have hSample : ∀ᶠ n in atTop,∀ t∈Icc (0:ℝ) 1,1≤F.a (s n,t) := by
    filter_upwards [hs.eventually ((tendsto_atTop.1 hMInf) 17),(tendsto_order.1 hSW).2 1 zero_lt_one]
      with n hn hnW
    exact actual_hofer_angular_row_one_le_of_large_mean_small_cutoff α hα R hR J F hJ
      (s n) (hs0 n) (by change 17≤m (s n) at hn; linarith) hnW
  let δ := fun n=>Real.sqrt ((nativeHalfSliceIntegral W (s n)).toReal)
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa only [Function.comp_def,Real.sqrt_zero] using
      (Real.continuous_sqrt.continuousAt (x:=0)).tendsto.comp hSW
  have hψ : Tendsto (fun n=>ψ (s n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hs)
  let e := fun n=>δ n/ψ (s n)
  have he : Tendsto e atTop (𝓝 0) := hδ.div_atTop hψ
  have hQ : Tendsto (fun n=>ψ (m (s n)/s n)) atTop (𝓝 (ψ L)) :=
    nativeFourthRoot_continuous.continuousAt.tendsto.comp (hSlope.comp hs)
  let K := fun n=>4*e n*(ψ (m (s n)/s n)+e n)^3
  have hK : Tendsto K atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero] using
      (he.const_mul (4:ℝ)).mul ((hQ.add he).pow 3)
  have hLow : Tendsto (fun n=>m (s n)/s n) atTop (𝓝 L) := hSlope.comp hs
  have hHigh : Tendsto (fun n=>m (s n)/s n+K n) atTop (𝓝 L) := by
    simpa only [add_zero] using hLow.add hK
  have hMax : Tendsto (fun n=>B (s n)/s n) atTop (𝓝 L) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hLow hHigh
      (Eventually.of_forall (fun n=>div_le_div_of_nonneg_right
        (native_half_longitudinal_mean_le_angular_max F.a F.smooth_a (s n) (hs0 n)) (hs0 n).le)) ?_
    filter_upwards [hSample] with n hn
    obtain ⟨t,ht,htB,_⟩ := native_half_angular_maximum_realized F.a F.smooth_a (s n) (hs0 n)
    obtain ⟨hm,hD⟩ := actual_hofer_angular_mean_difference_le_quantitative
      α hα R hR J F hJ (s n) (hs0 n) hn t ht
    change 1≤m (s n) at hm
    change |F.a (s n,t)-m (s n)|≤4*δ n*(ψ (m (s n))+δ n)^3 at hD
    rw [htB] at hD
    have hP : 0<ψ (s n) := nativeFourthRoot_pos (hs0 n)
    have hEq : (4*δ n*(ψ (m (s n))+δ n)^3)/s n=K n := by
      calc
        _=(4*δ n*(ψ (m (s n))+δ n)^3)/(ψ (s n))^4 :=
          congrArg (fun t : ℝ=>(4*δ n*(ψ (m (s n))+δ n)^3)/t)
            (nativeFourthRoot_pow_four (hs0 n).le).symm
        _=4*(δ n/ψ (s n))*(((ψ (m (s n))+δ n)/ψ (s n))^3) := by
          field_simp [hP.ne']
        _=K n := by
          dsimp only [K,e]
          rw [add_div,←nativeFourthRoot_div (zero_le_one.trans hm)]
    have hDiff : (B (s n)-m (s n))/s n≤K n := by
      rw [←hEq]
      exact div_le_div_of_nonneg_right ((le_abs_self _).trans hD) (hs0 n).le
    rw [sub_div] at hDiff
    linarith
  have hLap := actual_hofer_longitudinal_laplacian_nonnegative α hα R hR J F hJ
  exact ⟨L,hL₀,hAct,hSlope,
    native_periodic_subharmonic_angular_maximum_linear_barrier F.a F.smooth_a hPer hLap L s hs0 hs hMax⟩

#print axioms actual_finite_hofer_one_positive_action_row_affine_upper_barrier
end CannasHarness.Smooth.Ch11HoferEnergy
