import CannasHarness.Chapter11HoferNativeAngularMaximumContraction

/-! Full real-sequence unscaled angular asymptotics in the positive
direction and in L¹. The true one-step forcing is the vanishing
horizontal tail, with no finite-first-moment or jet assumption. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4700000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel

/-- Discrete contraction along real translates, uniform in the
starting fractional time. This proves a real atTop limit rather
than just convergence at integers. -/
theorem real_unit_step_contraction_vanishes_atTop (D T : ℝ→ℝ) (ρ : ℝ)
    (hρ : 0≤ρ) (hρ₁ : ρ<1)
    (hD0 : ∀ s>0,0≤D s)
    (hBound : ∀ R>1, ∃ C≥0, ∀ x∈Icc R (R+1),D x≤C)
    (hStep : ∀ s>1,D (s+1)≤ρ*D s+T s)
    (hT : Tendsto T atTop (𝓝 0)) : Tendsto D atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro z hz
    exact (eventually_gt_atTop (0:ℝ)).mono (fun s hs=>hz.trans_le (hD0 s hs))
  · intro ε hε
    have hδ : 0<ε*(1-ρ)/2 := div_pos (mul_pos hε (sub_pos.mpr hρ₁)) (by norm_num)
    obtain ⟨R0,hT0⟩ := eventually_atTop.mp ((tendsto_order.1 hT).2 _ hδ)
    let R := max (2:ℝ) R0
    have hR : 1<R := (show (1:ℝ)<2 by norm_num).trans_le (le_max_left _ _)
    obtain ⟨C,hC0,hC⟩ := hBound R hR
    have hIter (x : ℝ) (hx : x∈Icc R (R+1)) (n : ℕ) :
        D (x+n)≤ρ^n*C+ε/2 := by
      induction n with
      | zero =>
        simpa only [Nat.cast_zero,add_zero,pow_zero,one_mul] using
          (hC x hx).trans (le_add_of_nonneg_right (half_pos hε).le)
      | succ n ih =>
        have hxN : R≤x+(n:ℝ) := hx.1.trans (le_add_of_nonneg_right (Nat.cast_nonneg n))
        have hTn := hT0 (x+(n:ℝ)) ((le_max_right _ _).trans hxN)
        calc
          D (x+(n.succ:ℝ))=D ((x+n)+1) := by rw [Nat.cast_succ,add_assoc]
          _≤ρ*D (x+n)+T (x+n) := hStep _ (hR.trans_le hxN)
          _≤ρ*(ρ^n*C+ε/2)+ε*(1-ρ)/2 := add_le_add (mul_le_mul_of_nonneg_left ih hρ) hTn.le
          _=ρ^n.succ*C+ε/2 := by rw [pow_succ]; ring
    have hP : Tendsto (fun n : ℕ=>ρ^n*C) atTop (𝓝 0) := by
      simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ₁).mul_const C
    obtain ⟨N,hN⟩ := eventually_atTop.mp ((tendsto_order.1 hP).2 (ε/2) (half_pos hε))
    filter_upwards [eventually_ge_atTop (R+(N:ℝ))] with s hs
    let n := ⌊s-R⌋₊
    let x := s-(n:ℝ)
    have hsR : 0≤s-R := by linarith [Nat.cast_nonneg (α:=ℝ) N]
    have hn : n≥N := Nat.le_floor (by linarith)
    have hnx : (n:ℝ)≤s-R := Nat.floor_le hsR
    have hxn : s-R<(n:ℝ)+1 := Nat.lt_floor_add_one (s-R)
    have hx : x∈Icc R (R+1) := ⟨by dsimp [x]; linarith,by dsimp [x]; linarith⟩
    have hh := hIter x hx n
    have heq : x+(n:ℝ)=s := by dsimp [x]; ring
    rw [heq] at hh
    linarith [hN n hn]

theorem native_half_angular_absolute_deviation_le_twice_excess
    (f : P→ℝ) (hf : ContDiffOn ℝ ∞ f hoferOpenHalfPlane) (s : ℝ) (hs : 0<s) :
    (∫ t in (0:ℝ)..1,|f (s,t)-nativeHalfLongitudinalMean f s|)≤2*nativeHalfAngularExcess f s := by
  let m := nativeHalfLongitudinalMean f s
  let D := nativeHalfAngularExcess f s
  have hC : Continuous (fun t : ℝ=>f (s,t)) :=
    hf.continuousOn.comp_continuous (continuous_const.prodMk continuous_id) (fun t=>⟨hs,mem_univ t⟩)
  have hF : IntervalIntegrable (fun t : ℝ=>f (s,t)-m) volume 0 1 :=
    (hC.sub continuous_const).intervalIntegrable _ _
  have h0 : (∫ t in (0:ℝ)..1,f (s,t)-m)=0 := by
    rw [intervalIntegral.integral_sub (hC.intervalIntegrable _ _) intervalIntegrable_const,
      intervalIntegral.integral_const,sub_zero,one_smul]
    exact sub_self _
  have hD0 : 0≤D := native_half_angular_excess_nonnegative f hf s hs
  obtain ⟨_,_,_,hB⟩ := native_half_angular_maximum_realized f hf s hs
  have h := intervalIntegral.integral_mono_on zero_le_one hF.abs
    ((intervalIntegrable_const (c:=2*D)).sub hF) (fun t ht=>by
      have hx : f (s,t)-m≤D := sub_le_sub_right (hB t ht) m
      exact abs_le.mpr ⟨by linarith,by linarith⟩)
  rwa [intervalIntegral.integral_sub intervalIntegrable_const hF,intervalIntegral.integral_const,
    sub_zero,one_smul,h0,sub_zero] at h

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- A genuine given upward-escaping periodic finite-energy end
has unscaled upper angular excess tending to zero and two-sided
angular deviation tending to zero in literal L¹, on every late
row. No transverse lower uniform bound or nonlinear jet estimate. -/
theorem actual_finite_hofer_periodic_positive_end_unscaled_angular_L1
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→
      0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t)) :
    let m := nativeHalfLongitudinalMean F.a
    let D := nativeHalfAngularExcess F.a
    let T := fun q : ℝ=>(∫⁻ z in halfStripTail q,ENNReal.ofReal
      (nativeHalfHorizontalDensity α R J F.u z) ∂(volume.prod volume)).toReal
    ∃ L : ℝ,0<L ∧ Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      (∀ r>0,D (r+1)≤(1-Real.pi⁻¹)*D r+T r) ∧
      Tendsto D atTop (𝓝 0) ∧ Tendsto (fun s : ℝ=>∫ t in (0:ℝ)..1,|F.a (s,t)-m s|) atTop (𝓝 0) := by
  let B := nativeHalfAngularMaximum F.a
  let m := nativeHalfLongitudinalMean F.a
  let D := nativeHalfAngularExcess F.a
  let T := fun q : ℝ=>(∫⁻ z in halfStripTail q,ENNReal.ofReal
    (nativeHalfHorizontalDensity α R J F.u z) ∂(volume.prod volume)).toReal
  obtain ⟨L,hL,hA,_,hB,hBar⟩ :=
    actual_finite_hofer_periodic_positive_end_affine_upper_barrier α hα R hR J F hJ hSeam hPer hE hEscape
  obtain ⟨L',hA',_,hm0,hLoss0⟩ := actual_finite_hofer_mean_drift_and_tail_loss α hα R hR J F hJ hSeam hE
  have hId := tendsto_nhds_unique hA' hA
  subst L'
  let q := fun s : ℝ=>m s-L*s
  have hm : AntitoneOn q (Ioi (0:ℝ)) := hm0
  have hStep (r : ℝ) (hr : 0<r) : D (r+1)≤(1-Real.pi⁻¹)*D r+T r := by
    have hLap := actual_hofer_longitudinal_laplacian_nonnegative α hα R hR J F hJ
    have hh := native_periodic_subharmonic_angular_excess_contract F.a F.smooth_a hPer hLap L hBar hm
      (r+1) (by linarith)
    rw [add_sub_cancel_right] at hh
    have hL := (hLoss0 r hr (r+1) (by linarith)).2.2
    change q r-q (r+1)≤((r+1)-r)*T r at hL
    rw [add_sub_cancel_left,one_mul] at hL
    exact hh.trans (add_le_add le_rfl hL)
  let ρ := max (0:ℝ) (1-Real.pi⁻¹)
  have hρ0 : 0≤ρ := le_max_left _ _
  have hρ1 : ρ<1 := max_lt zero_lt_one (sub_lt_self _ (inv_pos.mpr Real.pi_pos))
  have hD0 (x : ℝ) (hx : 0<x) : 0≤D x := native_half_angular_excess_nonnegative F.a F.smooth_a x hx
  have hBound (r : ℝ) (hr : 1<r) : ∃ C≥0,∀ x∈Icc r (r+1),D x≤C := by
    let C := B r-L*r-q (r+1)
    have hQ (x : ℝ) (hx : x∈Icc r (r+1)) : D x≤C := by
      have hr0 : 0<r := by linarith
      have hX : 0<x := hr0.trans_le hx.1
      have h1 := hB (show r∈Ioi (0:ℝ) from hr0) (show x∈Ioi (0:ℝ) from hX) hx.1
      have h2 := hm (show x∈Ioi (0:ℝ) from hX) (show r+1∈Ioi (0:ℝ) by change 0<r+1; linarith) hx.2
      change B x-L*x≤B r-L*r at h1
      change m (r+1)-L*(r+1)≤m x-L*x at h2
      change B x-m x≤B r-L*r-(m (r+1)-L*(r+1))
      linarith
    exact ⟨C,(hD0 r (by linarith)).trans (hQ r ⟨le_rfl,by linarith⟩),hQ⟩
  have hT : Tendsto T atTop (𝓝 0) := by
    have ht := (actual_finite_hofer_halfStrip_tails_and_common_slices α hα R hR J F unitHoferCutoff hE).2.2.1
    have hComp := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp ht
    change Tendsto T atTop (𝓝 ((0:ℝ≥0∞).toReal)) at hComp
    rwa [ENNReal.toReal_zero] at hComp
  have hD : Tendsto D atTop (𝓝 0) := real_unit_step_contraction_vanishes_atTop D T ρ hρ0 hρ1 hD0 hBound
    (fun r hr=>(hStep r (by linarith)).trans (add_le_add
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (hD0 r (by linarith))) le_rfl)) hT
  refine ⟨L,hL,hA,hStep,hD,?_⟩
  have hHigh : Tendsto (fun s : ℝ=>2*D s) atTop (𝓝 0) := by
    simpa only [mul_zero] using hD.const_mul (2:ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hHigh
  · exact Eventually.of_forall (fun s=>intervalIntegral.integral_nonneg_of_forall zero_le_one (fun _=>abs_nonneg _))
  · exact (eventually_gt_atTop (0:ℝ)).mono
      (fun s hs=>native_half_angular_absolute_deviation_le_twice_excess F.a F.smooth_a s hs)

#print axioms real_unit_step_contraction_vanishes_atTop
#print axioms native_half_angular_absolute_deviation_le_twice_excess
#print axioms actual_finite_hofer_periodic_positive_end_unscaled_angular_L1
end CannasHarness.Smooth.Ch11HoferEnergy
