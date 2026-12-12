import CannasHarness.Chapter11HoferNativePositiveActionAffineBarrier
import CannasHarness.Chapter11HoferNativeUnscaledAngularL1

/-! Disk contraction with a directly verified affine upper bound.
The conclusion is angular L¹ on every late row, and requires no
pointwise upward escape. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4600000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel

/-- The generic disk iteration in terms of its literal upper
barrier and future horizontal loss, with no positive-end premise. -/
theorem native_affine_barrier_and_mean_loss_angular_L1
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>f (s,t)) 1)
    (hLap : ∀ z∈hoferOpenHalfPlane,0≤nativeCylinderLaplacian f z)
    (L : ℝ) (T : ℝ→ℝ) (hT : Tendsto T atTop (𝓝 0))
    (hBar : ∀ r>0,∀ s≥r,∀ t : ℝ,f (s,t)≤nativeHalfAngularMaximum f r+L*(s-r))
    (hB : AntitoneOn (fun s : ℝ=>nativeHalfAngularMaximum f s-L*s) (Ioi (0:ℝ)))
    (hm : AntitoneOn (fun s : ℝ=>nativeHalfLongitudinalMean f s-L*s) (Ioi (0:ℝ)))
    (hLoss : ∀ r>0,(nativeHalfLongitudinalMean f r-L*r)-
      (nativeHalfLongitudinalMean f (r+1)-L*(r+1))≤T r) :
    Tendsto (nativeHalfAngularExcess f) atTop (𝓝 0) ∧
    Tendsto (fun s : ℝ=>∫ t in (0:ℝ)..1,|f (s,t)-nativeHalfLongitudinalMean f s|) atTop (𝓝 0) := by
  let B := nativeHalfAngularMaximum f
  let m := nativeHalfLongitudinalMean f
  let D := nativeHalfAngularExcess f
  let q := fun s : ℝ=>m s-L*s
  let ρ := max (0:ℝ) (1-Real.pi⁻¹)
  have hρ0 : 0≤ρ := le_max_left _ _
  have hρ1 : ρ<1 := max_lt zero_lt_one (sub_lt_self _ (inv_pos.mpr Real.pi_pos))
  have hD0 (x : ℝ) (hx : 0<x) : 0≤D x :=
    native_half_angular_excess_nonnegative f hf x hx
  have hStep (r : ℝ) (hr : 1<r) : D (r+1)≤ρ*D r+T r := by
    have hh := native_periodic_subharmonic_angular_excess_contract f hf hPer hLap L hBar hm
      (r+1) (by linarith)
    rw [add_sub_cancel_right] at hh
    have hW := hLoss r (by linarith)
    change q r-q (r+1)≤T r at hW
    exact hh.trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hD0 r (by linarith))) hW)
  have hBound (r : ℝ) (hr : 1<r) : ∃ C≥0,∀ x∈Icc r (r+1),D x≤C := by
    let C := B r-L*r-q (r+1)
    have hQ (x : ℝ) (hx : x∈Icc r (r+1)) : D x≤C := by
      have hr0 : 0<r := by linarith
      have hx0 : 0<x := hr0.trans_le hx.1
      have h1 := hB (show r∈Ioi (0:ℝ) from hr0) (show x∈Ioi (0:ℝ) from hx0) hx.1
      have h2 := hm (show x∈Ioi (0:ℝ) from hx0)
        (show r+1∈Ioi (0:ℝ) by change 0<r+1; linarith) hx.2
      change B x-L*x≤B r-L*r at h1
      change m (r+1)-L*(r+1)≤m x-L*x at h2
      change B x-m x≤B r-L*r-(m (r+1)-L*(r+1))
      linarith
    exact ⟨C,(hD0 r (by linarith)).trans (hQ r ⟨le_rfl,by linarith⟩),hQ⟩
  have hD : Tendsto D atTop (𝓝 0) :=
    real_unit_step_contraction_vanishes_atTop D T ρ hρ0 hρ1 hD0 hBound hStep hT
  refine ⟨hD,?_⟩
  have hHigh : Tendsto (fun s : ℝ=>2*D s) atTop (𝓝 0) := by
    simpa only [mul_zero] using hD.const_mul (2:ℝ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hHigh
    (Eventually.of_forall (fun s=>intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _=>abs_nonneg _)))
    ((eventually_gt_atTop (0:ℝ)).mono (fun s hs=>native_half_angular_absolute_deviation_le_twice_excess f hf s hs))

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

theorem actual_finite_hofer_one_positive_action_row_angular_L1
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (r₀ : ℝ) (hr₀ : 0<r₀) (hPos : 0<nativeHalfSliceAction α F.u r₀) :
    ∃ L : ℝ,nativeHalfSliceAction α F.u r₀≤L ∧
      Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      Tendsto (nativeHalfAngularExcess F.a) atTop (𝓝 0) ∧
      Tendsto (fun s : ℝ=>∫ t in (0:ℝ)..1,|F.a (s,t)-nativeHalfLongitudinalMean F.a s|) atTop (𝓝 0) := by
  obtain ⟨L,hL,hA,_,hB,hBar⟩ :=
    actual_finite_hofer_one_positive_action_row_affine_upper_barrier α hα R hR J F hJ hSeam hPer hE r₀ hr₀ hPos
  obtain ⟨L',hA',_,hm,hLoss⟩ := actual_finite_hofer_mean_drift_and_tail_loss α hα R hR J F hJ hSeam hE
  have hEq := tendsto_nhds_unique hA' hA
  subst L'
  let T := fun q : ℝ=>(∫⁻ z in halfStripTail q,ENNReal.ofReal
    (nativeHalfHorizontalDensity α R J F.u z) ∂(volume.prod volume)).toReal
  have hT : Tendsto T atTop (𝓝 0) := by
    have ht := (actual_finite_hofer_halfStrip_tails_and_common_slices α hα R hR J F unitHoferCutoff hE).2.2.1
    have hComp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    change Tendsto T atTop (𝓝 ((0:ℝ≥0∞).toReal)) at hComp
    rwa [ENNReal.toReal_zero] at hComp
  have hStep (r : ℝ) (hr : 0<r) : (nativeHalfLongitudinalMean F.a r-L*r)-
      (nativeHalfLongitudinalMean F.a (r+1)-L*(r+1))≤T r := by
    have h := (hLoss r hr (r+1) (by linarith)).2.2
    change _≤((r+1)-r)*T r at h
    rwa [add_sub_cancel_left,one_mul] at h
  exact ⟨L,hL,hA,native_affine_barrier_and_mean_loss_angular_L1 F.a F.smooth_a hPer
    (actual_hofer_longitudinal_laplacian_nonnegative α hα R hR J F hJ) L T hT hBar hB hm hStep⟩

#print axioms native_affine_barrier_and_mean_loss_angular_L1
#print axioms actual_finite_hofer_one_positive_action_row_angular_L1
end CannasHarness.Smooth.Ch11HoferEnergy
