import CannasHarness.Chapter11HoferNativePositiveActionAngularL1
import CannasHarness.Chapter11HoferNativePeriodicEndSlabGradientDecay

/-! Longitudinal speed error and horizontal area decay in L¹ on
actual late unit slabs from one positive signed action row.
Anchor at the left edge of the enlarged slab, so the verified
one-sided mean-loss formula bounds the entire window at once. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5400000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def nativeHalfSignedSpeedAndArea (a H : P→ℝ) (L : ℝ) (z : P) : ℝ :=
  |nativeCylinderPartial a domainS z-L|+H z

theorem actual_finite_hofer_one_positive_action_row_signed_speed_slab
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (r₀ : ℝ) (hr₀ : 0<r₀) (hPos : 0<nativeHalfSliceAction α F.u r₀) :
    let H := nativeHalfHorizontalDensity α R J F.u
    ∃ L : ℝ,nativeHalfSliceAction α F.u r₀≤L ∧ Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      Tendsto (fun r : ℝ=>nativeCoordinateSlabIntegral (nativeHalfSignedSpeedAndArea F.a H L) r (r+1))
        atTop (𝓝 0) := by
  obtain ⟨L,hL,hAct,_,hAngular⟩ :=
    actual_finite_hofer_one_positive_action_row_angular_L1 α hα R hR J F hJ hSeam hPer hE r₀ hr₀ hPos
  obtain ⟨L',hAct',_,_,hLoss⟩ := actual_finite_hofer_mean_drift_and_tail_loss α hα R hR J F hJ hSeam hE
  have hSame := tendsto_nhds_unique hAct' hAct
  subst L'
  let H := nativeHalfHorizontalDensity α R J F.u
  let T := nativeHalfRealAreaTail H
  let m := nativeHalfLongitudinalMean F.a
  let q := fun x : ℝ=>m x-L*x
  let g := fun r (z : P)=>F.a z-(L*z.1+q (r-1))
  have hg (r : ℝ) : ContDiffOn ℝ ∞ (g r) hoferOpenHalfPlane :=
    F.smooth_a.sub ((contDiffOn_const.mul contDiff_fst.contDiffOn).add contDiffOn_const)
  have hGp (r x : ℝ) (hx : 0<x) : Function.Periodic (fun t : ℝ=>g r (x,t)) 1 := fun t=>by
    change F.a (x,t+1)-(L*x+q (r-1))=F.a (x,t)-(L*x+q (r-1))
    have h : F.a (x,t+1)=F.a (x,t) := hPer x hx t
    rw [h]
  have hPo (z : P) (hz : z∈hoferOpenHalfPlane) : nativeCylinderLaplacian F.a z=H z :=
    actual_hofer_longitudinal_poisson_eq_horizontal_density α hα R hR J F z hz
  have hHC : ContinuousOn H hoferOpenHalfPlane :=
    (native_cylinder_laplacian_smoothOn F.a F.smooth_a).continuousOn.congr (fun z hz=>(hPo z hz).symm)
  have hHN (z : P) (hz : z∈hoferOpenHalfPlane) : 0≤H z :=
    (hPo z hz) ▸ actual_hofer_longitudinal_laplacian_nonnegative α hα R hR J F hJ z hz
  have hT0 := actual_finite_hofer_halfStrip_tails_and_common_slices α hα R hR J F unitHoferCutoff hE
  have hFin (r : ℝ) (hr : 0≤r) :
      (∫⁻ z in halfStripTail r,ENNReal.ofReal (H z) ∂(volume.prod volume))<(∞ : ℝ≥0∞) :=
    (lintegral_mono_set (show halfStripTail r⊆halfStripBand from
      fun z hz=>⟨hr.trans_lt hz.1,hz.2⟩)).trans_lt hT0.1
  have hTD : Tendsto (fun r : ℝ=>T (r-1)) atTop (𝓝 0) := by
    have hT := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT0.2.2.1
    change Tendsto T atTop (𝓝 ((0:ℝ≥0∞).toReal)) at hT
    rw [ENNReal.toReal_zero] at hT
    apply hT.comp
    apply tendsto_atTop.2
    intro c
    exact (eventually_ge_atTop (c+1)).mono (fun r hr=>by linarith)
  let Z := fun r : ℝ=>nativeCoordinateSlabIntegral (fun z=>|g r z|) (r-1) (r+2)
  have hZ : Tendsto Z atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · exact fun b hb=>Eventually.of_forall
        (fun r=>hb.trans_le (MeasureTheory.integral_nonneg (fun _=>abs_nonneg _)))
    · intro ε hε
      obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.1 hAngular).2 (ε/20) (by positivity))
      filter_upwards [eventually_ge_atTop (K+1),(tendsto_order.1 hTD).2 (ε/20) (by positivity),
        eventually_gt_atTop (1:ℝ)] with r hrK hrT hr
      have hr1 : 0<r-1 := by linarith
      have hSC := native_coordinate_slab_mem_halfPlane (r-1) (r+2) hr1
      have hGC := (hg r).continuousOn.abs.mono hSC
      have hle : r-1≤r+2 := by linarith
      have hRi := native_slab_row_integral_intervalIntegrable (fun z=>|g r z|) (r-1) (r+2) hle hGC
      have hS (x : ℝ) (hx : x∈Icc (r-1) (r+2)) :
          (∫ t in (0:ℝ)..1,|g r (x,t)|)≤ε/20+3*T (r-1) := by
        have ⟨_,hn,hU⟩ := hLoss (r-1) hr1 x hx.1
        change 0≤q (r-1)-q x at hn
        change q (r-1)-q x≤(x-(r-1))*T (r-1) at hU
        have hM : |q x-q (r-1)|≤3*T (r-1) := by
          rw [abs_sub_comm,abs_of_nonneg hn]
          exact hU.trans (mul_le_mul_of_nonneg_right (by linarith [hx.2]) ENNReal.toReal_nonneg)
        have hx0 : 0<x := hr1.trans_le hx.1
        have hAC : Continuous (fun t : ℝ=>F.a (x,t)) := F.smooth_a.continuousOn.comp_continuous
          (continuous_const.prodMk continuous_id) (fun _=>⟨hx0,mem_univ _⟩)
        have hgC : Continuous (fun t : ℝ=>g r (x,t)) := (hg r).continuousOn.comp_continuous
          (continuous_const.prodMk continuous_id) (fun _=>⟨hx0,mem_univ _⟩)
        have hPC : Continuous (fun t : ℝ=>|F.a (x,t)-m x|) := (hAC.sub continuous_const).abs
        have hI := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (hgC.abs.intervalIntegrable _ _)
          ((hPC.add continuous_const).intervalIntegrable _ _) (fun t _=>by
            have he : g r (x,t)=(F.a (x,t)-m x)+(q x-q (r-1)) := by dsimp [g,q]; ring
            rw [he]
            exact (abs_add_le _ _).trans (add_le_add le_rfl hM))
        simp only [Pi.add_apply] at hI
        rw [intervalIntegral.integral_add (hPC.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_const,sub_zero,one_smul] at hI
        exact hI.trans (add_le_add (hK x (by linarith [hx.1])).le le_rfl)
      have h0 := intervalIntegral.integral_mono_on (μ:=volume) hle hRi intervalIntegrable_const hS
      rw [intervalIntegral.integral_const,smul_eq_mul,show (r+2)-(r-1)=3 by ring] at h0
      rw [show Z r=(∫ x in (r-1)..(r+2),∫ t in (0:ℝ)..1,|g r (x,t)|) from
        native_coordinate_slab_integral_iterated _ _ _ hle hGC]
      change T (r-1)<ε/20 at hrT
      linarith
  let A := fun z : P=>|nativeCylinderPartial F.a domainS z-L|
  let B := nativeHalfSignedSpeedAndArea F.a H L
  let Y := fun r : ℝ=>nativeCoordinateSlabIntegral B r (r+1)
  have hY (r : ℝ) (hr : 1<r) : 0≤Y r ∧ Y r≤4*Z r+3*T (r-1) := by
    have hr0 : 0<r := by linarith
    have hr1 : 0<r-1 := by linarith
    have hSC := native_coordinate_slab_mem_halfPlane r (r+1) hr0
    have hW := native_periodic_poisson_slab_W11_no_extra_seam (g r) (hg r) (hGp r) r hr
    have h1 : nativeCoordinateSlabIntegral (fun z=>|nativeCylinderPartial (g r) domainS z|) r (r+1)=
        nativeCoordinateSlabIntegral A r (r+1) := by
      apply setIntegral_congr_fun (native_coordinate_slab_measurable _ _)
      intro z hz
      exact congrArg abs (native_halfPlane_affine_sub_partials F.a F.smooth_a L (q (r-1)) z.1 z.2 (hSC hz).1).1
    have h2 : nativeCoordinateSlabIntegral (fun z=>|nativeCylinderLaplacian (g r) z|) (r-1) (r+2)=
        nativeCoordinateSlabIntegral H (r-1) (r+2) := by
      apply setIntegral_congr_fun (native_coordinate_slab_measurable _ _)
      intro z hz
      have hz' := native_coordinate_slab_mem_halfPlane (r-1) (r+2) hr1 hz
      have hh := (native_halfPlane_affine_sub_partials F.a F.smooth_a L (q (r-1)) z.1 z.2 hz'.1).2.2
      exact (congrArg abs (hh.trans (hPo z hz'))).trans (abs_of_nonneg (hHN z hz'))
    rw [h1,h2] at hW
    have hMass := native_half_area_closed_slab_le_tail H hHC hHN (r-1) (r+2) hr1 (hFin _ hr1.le)
    have hSmall := native_half_area_closed_slab_le_tail H hHC hHN r (r+1) hr0 (hFin _ hr0.le)
    have hTle : T r≤T (r-1) := ENNReal.toReal_mono (hFin _ hr1.le).ne
      (lintegral_mono_set (fun z hz=>⟨(show r-1≤r by linarith).trans_lt hz.1,hz.2⟩))
    have hA : IntegrableOn A (nativeCoordinateSlab r (r+1)) volume :=
      (((nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainS).continuousOn.sub continuousOn_const).abs.mono
        hSC).integrableOn_compact (native_coordinate_slab_compact _ _)
    have hH : IntegrableOn H (nativeCoordinateSlab r (r+1)) volume :=
      (hHC.mono hSC).integrableOn_compact (native_coordinate_slab_compact _ _)
    refine ⟨setIntegral_nonneg (native_coordinate_slab_measurable _ _)
      (fun z hz=>add_nonneg (abs_nonneg _) (hHN z (hSC hz))),?_⟩
    change (∫ z in nativeCoordinateSlab r (r+1),A z+H z)≤_
    rw [integral_add hA hH]
    change nativeCoordinateSlabIntegral A r (r+1)+nativeCoordinateSlabIntegral H r (r+1)≤_
    have hN : 0≤nativeCoordinateSlabIntegral (fun z=>|nativeCylinderPartial (g r) domainT z|) r (r+1) :=
      MeasureTheory.integral_nonneg (fun _=>abs_nonneg _)
    change nativeCoordinateSlabIntegral H (r-1) (r+2)≤T (r-1) at hMass
    change nativeCoordinateSlabIntegral H r (r+1)≤T r at hSmall
    change nativeCoordinateSlabIntegral A r (r+1)+_≤4*Z r+_ at hW
    linarith
  have hUp : Tendsto (fun r : ℝ=>4*Z r+3*T (r-1)) atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (hZ.const_mul (4:ℝ)).add (hTD.const_mul (3:ℝ))
  exact ⟨L,hL,hAct,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hUp
      ((eventually_gt_atTop (1:ℝ)).mono (fun r hr=>(hY r hr).1))
      ((eventually_gt_atTop (1:ℝ)).mono (fun r hr=>(hY r hr).2))⟩

#print axioms actual_finite_hofer_one_positive_action_row_signed_speed_slab
end CannasHarness.Smooth.Ch11HoferEnergy
