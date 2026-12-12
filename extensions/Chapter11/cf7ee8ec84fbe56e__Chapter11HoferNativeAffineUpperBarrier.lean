import CannasHarness.Chapter11HoferNativePeriodicEnvelope
import CannasHarness.Chapter11HoferNativeAngularSublinearAsymptotics

/-! The upper angular envelope of an actual positive periodic
finite-Hofer-energy end never rises relative to its true action
line. This is an unscaled, all-slice barrier, not a restatement
of the oscillation estimate along selected slices. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3300000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel
local notation "ψ" => nativeFourthRoot

/-- A sample of true angular maxima has the mean's linear slope.
The proof uses the strict sublinear predecessor at actual positive
times, not a supplied estimate of the supremum. -/
theorem native_mean_slope_to_sampled_angular_maximum_slope
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (L : ℝ) (u : ℕ→ℝ)
    (hu0 : ∀ n,0<u n) (hu : Tendsto u atTop atTop)
    (hm : Tendsto (fun s : ℝ=>nativeHalfLongitudinalMean f s/s) atTop (𝓝 L))
    (hU : TendstoUniformlyOn
      (fun n t=>(f (u n,t)-nativeHalfLongitudinalMean f (u n))/(ψ (u n))^3)
      (fun _ : ℝ=>0) atTop (Icc (0:ℝ) 1)) :
    Tendsto (fun n=>nativeHalfAngularMaximum f (u n)/u n) atTop (𝓝 L) := by
  let m := nativeHalfLongitudinalMean f
  let B := nativeHalfAngularMaximum f
  have hM : Tendsto (fun n=>m (u n)/u n) atTop (𝓝 L) := hm.comp hu
  have hPos (n : ℕ) : 0<ψ (u n) := nativeFourthRoot_pos (hu0 n)
  have hψ : Tendsto (fun n=>ψ (u n)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp hu)
  have hE : Tendsto (fun n=>(ψ (u n))^3/u n) atTop (𝓝 0) := by
    apply (tendsto_inv_atTop_zero.comp hψ).congr
    intro n
    change (ψ (u n))⁻¹=(ψ (u n))^3/u n
    have h4 := nativeFourthRoot_pow_four (hu0 n).le
    calc
      _=(ψ (u n))^3/(ψ (u n))^4 := by field_simp [(hPos n).ne']
      _=_:=congrArg (fun d : ℝ=>(ψ (u n))^3/d) h4
  have hHigh : Tendsto (fun n=>m (u n)/u n+(ψ (u n))^3/u n) atTop (𝓝 L) := by
    simpa only [add_zero] using hM.add hE
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hM hHigh
    (Eventually.of_forall (fun n=>div_le_div_of_nonneg_right
      (native_half_longitudinal_mean_le_angular_max f hf (u n) (hu0 n)) (hu0 n).le)) ?_
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hU) 1 zero_lt_one] with n hn
  obtain ⟨t,ht,hT,_⟩ := native_half_angular_maximum_realized f hf (u n) (hu0 n)
  have hh := hn t ht
  rw [Real.dist_eq,zero_sub,abs_neg,hT] at hh
  have hh1 := (le_abs_self _).trans hh.le
  have hh2 := (div_le_iff₀ (pow_pos (hPos n) 3)).mp hh1
  rw [one_mul] at hh2
  rw [←add_div]
  apply div_le_div_of_nonneg_right _ (hu0 n).le
  change B (u n)-m (u n)≤(ψ (u n))^3 at hh2
  linarith

/-- A periodic subharmonic cylinder with sampled angular growth
slope L has an exact antitone renormalized maximum. Every row
bounds the entire later cylinder by the affine tangent slope L. -/
theorem native_periodic_subharmonic_angular_maximum_linear_barrier
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane)
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>f (s,t)) 1)
    (hLap : ∀ z∈hoferOpenHalfPlane,0≤nativeCylinderLaplacian f z)
    (L : ℝ) (u : ℕ→ℝ) (hu0 : ∀ n,0<u n) (hu : Tendsto u atTop atTop)
    (hB : Tendsto (fun n=>nativeHalfAngularMaximum f (u n)/u n) atTop (𝓝 L)) :
    AntitoneOn (fun s : ℝ=>nativeHalfAngularMaximum f s-L*s) (Ioi (0:ℝ)) ∧
    ∀ r>0,∀ s≥r,∀ t : ℝ,f (s,t)≤nativeHalfAngularMaximum f r+L*(s-r) := by
  let B := nativeHalfAngularMaximum f
  have hAnt : AntitoneOn (fun s : ℝ=> B s-L*s) (Ioi (0:ℝ)) := by
    intro r hr s _ hrs
    have h1 : Tendsto (fun n=>(B (u n)-B r)/u n) atTop (𝓝 L) := by
      simpa only [sub_div,sub_zero] using
        (hB.sub (tendsto_const_nhds.div_atTop hu : Tendsto (fun n=>B r/u n) atTop (𝓝 0)))
    have h2 : Tendsto (fun n=>(u n-r)/u n) atTop (𝓝 1) := by
      have hh := (tendsto_const_nhds (x:=(1:ℝ))).sub
        (tendsto_const_nhds.div_atTop hu : Tendsto (fun n=>r/u n) atTop (𝓝 0))
      simpa only [sub_div,div_self (hu0 _).ne',sub_zero] using hh
    have h3 : Tendsto (fun n=>(B (u n)-B r)/(u n-r)) atTop (𝓝 L) := by
      have hh := (h1.div h2 one_ne_zero)
      rw [div_one] at hh
      apply hh.congr
      intro n
      exact div_div_div_cancel_right₀ (hu0 n).ne' _ _
    have h4 : Tendsto (fun n=>B r+(s-r)*((B (u n)-B r)/(u n-r))) atTop
        (𝓝 (B r+(s-r)*L)) := tendsto_const_nhds.add (tendsto_const_nhds.mul h3)
    have hLe : ∀ᶠ n in atTop,B s≤B r+(s-r)*((B (u n)-B r)/(u n-r)) := by
      filter_upwards [(tendsto_atTop.1 hu) (max (r+1) s)] with n hn
      have h1 : r<u n := lt_of_lt_of_le (by linarith) ((le_max_left (r+1) s).trans hn)
      exact native_periodic_subharmonic_angular_maximum_chord f hf hPer hLap r (u n) s hr h1
        ⟨hrs,(le_max_right (r+1) s).trans hn⟩
    have hLim : B s≤B r+(s-r)*L := ge_of_tendsto h4 hLe
    change B s-L*s≤B r-L*r
    linarith
  refine ⟨hAnt,?_⟩
  intro r hr s hrs t
  have hs : 0<s := hr.trans_le hrs
  obtain ⟨_,_,_,hm⟩ := native_half_angular_maximum_realized f hf s hs
  have ht := hm (Int.fract t) ⟨Int.fract_nonneg t,(Int.fract_lt_one t).le⟩
  rw [←native_periodic_real_eq_at_fract _ (hPer s hs) t] at ht
  have h := hAnt hr hs hrs
  change B s-L*s≤B r-L*r at h
  change f (s,t)≤B r+L*(s-r)
  linarith

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- The genuine action L, not a freely supplied slope, controls
the longitudinal coordinate by a sharp affine upper barrier on
all later rows and all angular points of a true periodic end. -/
theorem actual_finite_hofer_periodic_positive_end_affine_upper_barrier
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v, Form.eval₁ α p v=0 →
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t)) :
    ∃ L : ℝ,0<L ∧ Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      Tendsto (fun s : ℝ=>nativeHalfLongitudinalMean F.a s/s) atTop (𝓝 L) ∧
      AntitoneOn (fun s : ℝ=>nativeHalfAngularMaximum F.a s-L*s) (Ioi (0:ℝ)) ∧
      ∀ r>0,∀ s≥r,∀ t : ℝ,F.a (s,t)≤nativeHalfAngularMaximum F.a r+L*(s-r) := by
  obtain ⟨L,u,hL,hu0,hu,hAct,hm,_,_,hU⟩ :=
    actual_finite_hofer_positive_end_angular_variation_littleO_three_quarters_on_late_slices
      α hα R hR J F hJ hSeam hE hEscape
  have hB := native_mean_slope_to_sampled_angular_maximum_slope F.a F.smooth_a L u hu0 hu hm hU
  have hLap := actual_hofer_longitudinal_laplacian_nonnegative α hα R hR J F hJ
  exact ⟨L,hL,hAct,hm,
    native_periodic_subharmonic_angular_maximum_linear_barrier F.a F.smooth_a hPer hLap L u hu0 hu hB⟩

#print axioms native_mean_slope_to_sampled_angular_maximum_slope
#print axioms native_periodic_subharmonic_angular_maximum_linear_barrier
#print axioms actual_finite_hofer_periodic_positive_end_affine_upper_barrier
end CannasHarness.Smooth.Ch11HoferEnergy
