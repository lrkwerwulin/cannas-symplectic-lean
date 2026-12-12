import CannasHarness.Chapter11HoferNativePeriodicPoissonDerivatives
import CannasHarness.Chapter11HoferNativeUnscaledAngularL1

/-! Applying the native local Green estimate to the actual action
line anchored at a late row proves unscaled gradient L¹ decay on
every late unit slab of a given periodic finite-energy end. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5700000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel

def nativeHalfRealAreaTail (H : P→ℝ) (r : ℝ) : ℝ :=
  (∫⁻ z in halfStripTail r,ENNReal.ofReal (H z) ∂(volume.prod volume)).toReal

theorem native_half_area_closed_slab_le_tail (H : P→ℝ)
    (hC : ContinuousOn H hoferOpenHalfPlane)
    (hN : ∀ z∈hoferOpenHalfPlane,0≤H z)
    (a b : ℝ) (ha : 0<a)
    (hFin : (∫⁻ z in halfStripTail a,ENNReal.ofReal (H z) ∂(volume.prod volume))<(∞ : ℝ≥0∞)) :
    nativeCoordinateSlabIntegral H a b≤nativeHalfRealAreaTail H a := by
  let S := nativeCoordinateSlab a b
  let Q := Ioc a b×ˢ Ioc (0:ℝ) 1
  let μ := (volume : Measure ℝ)
  have hMS : MeasurableSet S := native_coordinate_slab_measurable _ _
  have hSC := native_coordinate_slab_mem_halfPlane a b ha
  have hR : (μ.prod μ).restrict S=(μ.prod μ).restrict Q := by
    calc
      _ = (μ.restrict (Icc a b)).prod (μ.restrict (Icc (0:ℝ) 1)) := (Measure.prod_restrict _ _).symm
      _ = (μ.restrict (Ioc a b)).prod (μ.restrict (Ioc (0:ℝ) 1)) :=
        congrArg₂ Measure.prod (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm)
          (Measure.restrict_congr_set Ioc_ae_eq_Icc.symm)
      _ =_:=Measure.prod_restrict _ _
  have hI : IntegrableOn H S (μ.prod μ) :=
    (hC.mono hSC).integrableOn_compact (native_coordinate_slab_compact _ _)
  have hNae : 0≤ᵐ[(μ.prod μ).restrict S] H :=
    (ae_restrict_iff' hMS).mpr (Eventually.of_forall (fun z hz=>hN z (hSC hz)))
  change (∫ z in S,H z ∂(μ.prod μ))≤_
  rw [integral_eq_lintegral_of_nonneg_ae hNae hI.aestronglyMeasurable,hR]
  exact ENNReal.toReal_mono hFin.ne (lintegral_mono_set (fun z hz=>⟨hz.1.1,hz.2⟩))

theorem native_slab_row_integral_intervalIntegrable (g : P→ℝ) (a b : ℝ) (hab : a≤b)
    (hg : ContinuousOn g (nativeCoordinateSlab a b)) :
    IntervalIntegrable (fun x : ℝ=>∫ t in (0:ℝ)..1,g (x,t)) volume a b := by
  have hI : IntegrableOn g (nativeCoordinateSlab a b) (volume : Measure P) :=
    hg.integrableOn_compact (native_coordinate_slab_compact _ _)
  have hIR : Integrable g (((volume : Measure ℝ).restrict (Icc a b)).prod
      ((volume : Measure ℝ).restrict (Icc (0:ℝ) 1))) := by
    rwa [Measure.prod_restrict]
  have hI2 : IntegrableOn (fun x : ℝ=>∫ t in Icc (0:ℝ) 1,g (x,t)) (Icc a b) volume := hIR.integral_prod_left
  simp_rw [integral_Icc_eq_integral_Ioc,←intervalIntegral.integral_of_le zero_le_one] at hI2
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mpr (hI2.mono_set Ioc_subset_Icc_self)

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

def nativeHalfPositiveEndSpeedError (a H : P→ℝ) (L : ℝ) (z : P) : ℝ :=
  |nativeCylinderPartial a domainS z-L|+|nativeCylinderPartial a domainT z|+H z

theorem actual_finite_hofer_periodic_positive_end_slab_gradient_L1
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeHalfStripCRMap α R J)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hSeam : ∀ s>0,F.u (s,1)=F.u (s,0))
    (hPer : ∀ s>0,Function.Periodic (fun t : ℝ=>F.a (s,t)) 1)
    (hE : actualOpenDomainHoferEnergy α F.u F.a halfStripBand<(∞ : ℝ≥0∞))
    (hEscape : ∀ C : ℝ,∀ᶠ s in atTop,∀ t∈Icc (0:ℝ) 1,C≤F.a (s,t)) :
    let H := nativeHalfHorizontalDensity α R J F.u
    ∃ L : ℝ,0<L ∧ Tendsto (nativeHalfSliceAction α F.u) atTop (𝓝 L) ∧
      Tendsto (fun s : ℝ=>nativeCoordinateSlabIntegral (nativeHalfPositiveEndSpeedError F.a H L) s (s+1))
        atTop (𝓝 0) := by
  let H := nativeHalfHorizontalDensity α R J F.u
  let T := nativeHalfRealAreaTail H
  let m := nativeHalfLongitudinalMean F.a
  obtain ⟨L,hL,hAction,_,_,hAngular⟩ :=
    actual_finite_hofer_periodic_positive_end_unscaled_angular_L1 α hα R hR J F hJ hSeam hPer hE hEscape
  obtain ⟨L',hAction',_,_,hLoss⟩ := actual_finite_hofer_mean_drift_and_tail_loss α hα R hR J F hJ hSeam hE
  have hSame := tendsto_nhds_unique hAction' hAction
  subst L'
  let q := fun s : ℝ=>m s-L*s
  let A := fun s : ℝ=>∫ t in (0:ℝ)..1,|F.a (s,t)-m s|
  let g := fun s (z : P)=>F.a z-(L*z.1+q s)
  have hg (s : ℝ) : ContDiffOn ℝ ∞ (g s) hoferOpenHalfPlane := F.smooth_a.sub
    ((contDiffOn_const.mul contDiff_fst.contDiffOn).add contDiffOn_const)
  have hGp (s x : ℝ) (hx : 0<x) : Function.Periodic (fun t : ℝ=>g s (x,t)) 1 := fun t=>by
    have hp : F.a (x,t+1)=F.a (x,t) := hPer x hx t
    change F.a (x,t+1)-(L*x+q s)=F.a (x,t)-(L*x+q s)
    rw [hp]
  have hGrad (s : ℝ) (z : P) (hz : z∈hoferOpenHalfPlane) :=
    native_halfPlane_affine_sub_partials F.a F.smooth_a L (q s) z.1 z.2 hz.1
  have hPoisson (z : P) (hz : z∈hoferOpenHalfPlane) : nativeCylinderLaplacian F.a z=H z :=
    actual_hofer_longitudinal_poisson_eq_horizontal_density α hα R hR J F z hz
  have hHC : ContinuousOn H hoferOpenHalfPlane :=
    (native_cylinder_laplacian_smoothOn F.a F.smooth_a).continuousOn.congr (fun z hz=>(hPoisson z hz).symm)
  have hHN (z : P) (hz : z∈hoferOpenHalfPlane) : 0≤H z :=
    (hPoisson z hz) ▸ actual_hofer_longitudinal_laplacian_nonnegative α hα R hR J F hJ z hz
  have hT0 := actual_finite_hofer_halfStrip_tails_and_common_slices α hα R hR J F unitHoferCutoff hE
  have hFin (r : ℝ) (hr : 0≤r) :
      (∫⁻ z in halfStripTail r, ENNReal.ofReal (H z) ∂(volume.prod volume))<(∞ : ℝ≥0∞) :=
    (lintegral_mono_set (show halfStripTail r⊆halfStripBand from
      fun z hz=>⟨hr.trans_lt hz.1,hz.2⟩)).trans_lt hT0.1
  have hT : Tendsto T atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hT0.2.2.1
    change Tendsto T atTop (𝓝 ((0:ℝ≥0∞).toReal)) at h
    rwa [ENNReal.toReal_zero] at h
  have hAnt (r r' : ℝ) (hr : 0≤r) (hle : r≤r') : T r'≤T r :=
    ENNReal.toReal_mono (hFin r hr).ne (lintegral_mono_set (fun z hz=>⟨hle.trans_lt hz.1,hz.2⟩))
  have hTLim : Tendsto (fun r : ℝ=>T (r-1)) atTop (𝓝 0) := by
    have hShift : Tendsto (fun r : ℝ=>r-1) atTop atTop := by
      apply tendsto_atTop.2
      intro K
      exact (eventually_ge_atTop (K+1)).mono (fun r hr=>by linarith)
    exact hT.comp hShift
  have hM (r x : ℝ) (hr : 1<r) (hx : x∈Icc (r-1) (r+2)) : |q x-q r|≤2*T (r-1) := by
    have h0 : 0<r-1 := by linarith
    have hr0 : 0<r := by linarith
    have hx0 : 0<x := h0.trans_le hx.1
    have hTn : 0≤T (r-1) := ENNReal.toReal_nonneg
    rcases le_total x r with h | h
    · obtain ⟨_,hN,hU⟩ := hLoss x hx0 r h
      change 0≤q x-q r at hN
      change q x-q r≤(r-x)*T x at hU
      rw [abs_of_nonneg hN]
      exact hU.trans (mul_le_mul (by linarith [hx.1]) (hAnt (r-1) x h0.le hx.1) ENNReal.toReal_nonneg (by norm_num))
    · obtain ⟨_,hN,hU⟩ := hLoss r hr0 x h
      change 0≤q r-q x at hN
      change q r-q x≤(x-r)*T r at hU
      rw [abs_sub_comm,abs_of_nonneg hN]
      exact hU.trans (mul_le_mul (by linarith [hx.2]) (hAnt (r-1) r h0.le (by linarith))
        ENNReal.toReal_nonneg (by norm_num))
  let Z := fun r : ℝ=>nativeCoordinateSlabIntegral (fun z=>|g r z|) (r-1) (r+2)
  have hZ : Tendsto Z atTop (𝓝 0) := by
    apply tendsto_order.2
    constructor
    · intro b hb
      exact Eventually.of_forall (fun r=>hb.trans_le (MeasureTheory.integral_nonneg (fun _=>abs_nonneg _)))
    · intro ε hε
      obtain ⟨K,hK⟩ := eventually_atTop.mp ((tendsto_order.1 hAngular).2 (ε/20) (by positivity))
      filter_upwards [eventually_ge_atTop (K+1),(tendsto_order.1 hTLim).2 (ε/20) (by positivity),
        eventually_gt_atTop (1:ℝ)] with r hrK hrT hr
      have hSC := native_coordinate_slab_mem_halfPlane (r-1) (r+2) (show 0<r-1 by linarith)
      have hGC := (hg r).continuousOn.abs.mono hSC
      have hle : r-1≤r+2 := by linarith
      have hRi := native_slab_row_integral_intervalIntegrable (fun z=>|g r z|) (r-1) (r+2) hle hGC
      have hS (x : ℝ) (hx : x∈Icc (r-1) (r+2)) :
          (∫ t in (0:ℝ)..1,|g r (x,t)|)≤ε/20+2*T (r-1) := by
        have hx0 : 0<x := (show 0<r-1 by linarith).trans_le hx.1
        have hAC : Continuous (fun t : ℝ=>F.a (x,t)) := F.smooth_a.continuousOn.comp_continuous
          (continuous_const.prodMk continuous_id) (fun _=>⟨hx0,mem_univ _⟩)
        have hgC : Continuous (fun t : ℝ=>g r (x,t)) := (hg r).continuousOn.comp_continuous
          (continuous_const.prodMk continuous_id) (fun _=>⟨hx0,mem_univ _⟩)
        have hMC : Continuous (fun t : ℝ=>|F.a (x,t)-m x|+2*T (r-1)) :=
          (hAC.sub continuous_const).abs.add continuous_const
        have hInt := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (hgC.abs.intervalIntegrable _ _)
          (hMC.intervalIntegrable _ _) (fun t _=>by
            have he : g r (x,t)=(F.a (x,t)-m x)+(q x-q r) := by dsimp [g,q]; ring
            rw [he]
            exact (abs_add_le _ _).trans (add_le_add le_rfl (hM r x hr hx)))
        rw [intervalIntegral.integral_add ((hAC.sub continuous_const).abs.intervalIntegrable _ _)
          intervalIntegrable_const,intervalIntegral.integral_const,sub_zero,one_smul] at hInt
        exact hInt.trans (add_le_add (hK x (by linarith [hx.1])).le le_rfl)
      have h0 := intervalIntegral.integral_mono_on (μ:=volume) hle hRi intervalIntegrable_const hS
      rw [intervalIntegral.integral_const,smul_eq_mul,show (r+2)-(r-1)=3 by ring] at h0
      rw [show Z r=(∫ x in (r-1)..(r+2),∫ t in (0:ℝ)..1,|g r (x,t)|) from
        native_coordinate_slab_integral_iterated _ _ _ hle hGC]
      change T (r-1)<ε/20 at hrT
      linarith
  let D1 := fun r=>nativeCoordinateSlabIntegral (fun z=>|nativeCylinderPartial F.a domainS z-L|) r (r+1)
  let D2 := fun r=>nativeCoordinateSlabIntegral (fun z=>|nativeCylinderPartial F.a domainT z|) r (r+1)
  let D0 := fun r=>nativeCoordinateSlabIntegral H r (r+1)
  have hUpper (r : ℝ) (hr : 1<r) : D1 r+D2 r+D0 r≤4*Z r+3*T (r-1) := by
    have h0 : 0<r-1 := by linarith
    have hr0 : 0<r := by linarith
    have hW := native_periodic_poisson_slab_W11_no_extra_seam (g r) (hg r) (hGp r) r hr
    have hE1 : nativeCoordinateSlabIntegral (fun z=>|nativeCylinderPartial (g r) domainS z|) r (r+1)=D1 r := by
      apply setIntegral_congr_fun (native_coordinate_slab_measurable _ _)
      intro z hz
      exact congrArg abs (hGrad r z (native_coordinate_slab_mem_halfPlane _ _ hr0 hz)).1
    have hE2 : nativeCoordinateSlabIntegral (fun z=>|nativeCylinderPartial (g r) domainT z|) r (r+1)=D2 r := by
      apply setIntegral_congr_fun (native_coordinate_slab_measurable _ _)
      intro z hz
      exact congrArg abs (hGrad r z (native_coordinate_slab_mem_halfPlane _ _ hr0 hz)).2.1
    have hE0 : nativeCoordinateSlabIntegral (fun z=>|nativeCylinderLaplacian (g r) z|) (r-1) (r+2)
        =nativeCoordinateSlabIntegral H (r-1) (r+2) := by
      apply setIntegral_congr_fun (native_coordinate_slab_measurable _ _)
      intro z hz
      have hXZ := native_coordinate_slab_mem_halfPlane _ _ h0 hz
      exact (congrArg abs ((hGrad r z hXZ).2.2.trans (hPoisson z hXZ))).trans (abs_of_nonneg (hHN z hXZ))
    rw [hE1,hE2,hE0] at hW
    have hBig := native_half_area_closed_slab_le_tail H hHC hHN (r-1) (r+2) h0 (hFin _ h0.le)
    have hRow := native_half_area_closed_slab_le_tail H hHC hHN r (r+1) hr0 (hFin _ hr0.le)
    change nativeCoordinateSlabIntegral H (r-1) (r+2)≤T (r-1) at hBig
    change D0 r≤T r at hRow
    change D1 r+D2 r≤4*Z r+2*nativeCoordinateSlabIntegral H (r-1) (r+2) at hW
    linarith [hAnt (r-1) r h0.le (by linarith)]
  have hSum : Tendsto (fun r=>D1 r+D2 r+D0 r) atTop (𝓝 0) := by
    have hHigh : Tendsto (fun r=>4*Z r+3*T (r-1)) atTop (𝓝 0) := by
      simpa only [mul_zero,add_zero] using (hZ.const_mul (4:ℝ)).add (hTLim.const_mul (3:ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hHigh ?_
      ((eventually_gt_atTop (1:ℝ)).mono hUpper)
    filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
    have hD1 : 0≤D1 r := MeasureTheory.integral_nonneg (fun _=>abs_nonneg _)
    have hD2 : 0≤D2 r := MeasureTheory.integral_nonneg (fun _=>abs_nonneg _)
    have hD0 : 0≤D0 r := setIntegral_nonneg (native_coordinate_slab_measurable _ _)
      (fun z hz=>hHN z (native_coordinate_slab_mem_halfPlane _ _ (by linarith) hz))
    linarith
  refine ⟨L,hL,hAction,hSum.congr' ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ)] with r hr
  have hS := native_coordinate_slab_mem_halfPlane r (r+1) (show 0<r by linarith)
  have hI1 : IntegrableOn (fun z : P=>|nativeCylinderPartial F.a domainS z-L|) (nativeCoordinateSlab r (r+1)) volume :=
    (((nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainS).continuousOn.sub continuousOn_const).abs.mono
      hS).integrableOn_compact (native_coordinate_slab_compact _ _)
  have hI2 : IntegrableOn (fun z : P=>|nativeCylinderPartial F.a domainT z|) (nativeCoordinateSlab r (r+1)) volume :=
    (((nativeCylinderPartial_smoothOn_halfPlane F.a F.smooth_a domainT).continuousOn.abs).mono hS).integrableOn_compact
      (native_coordinate_slab_compact _ _)
  have hI0 : IntegrableOn H (nativeCoordinateSlab r (r+1)) volume :=
    (hHC.mono hS).integrableOn_compact (native_coordinate_slab_compact _ _)
  change D1 r+D2 r+D0 r=nativeCoordinateSlabIntegral (nativeHalfPositiveEndSpeedError F.a H L) r (r+1)
  unfold D1 D2 D0 nativeCoordinateSlabIntegral nativeHalfPositiveEndSpeedError
  have hI12 : IntegrableOn (fun z : P=>|nativeCylinderPartial F.a domainS z-L|+|nativeCylinderPartial F.a domainT z|)
      (nativeCoordinateSlab r (r+1)) volume := hI1.add hI2
  rw [integral_add hI12 hI0,integral_add hI1 hI2]

#print axioms native_half_area_closed_slab_le_tail
#print axioms native_slab_row_integral_intervalIntegrable
#print axioms actual_finite_hofer_periodic_positive_end_slab_gradient_L1
end CannasHarness.Smooth.Ch11HoferEnergy
