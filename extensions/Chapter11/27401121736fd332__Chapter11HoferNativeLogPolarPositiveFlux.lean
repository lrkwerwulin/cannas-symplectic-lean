import CannasHarness.Chapter11HoferNativeLogPolarCutoffNaturality
import CannasHarness.Chapter11HoferNativeShrinkingLogPolarAction

/-! A genuine nonzero horizontal-area patch and a smooth Cartesian
center give a strictly positive outer signed action. Annular
Stokes has outer minus inner sign; no action is assigned at either
row. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5700000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Function Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]

/-- Unweighted actual annular Stokes in the oriented log-polar
coordinates, using the genuine outer loop minus the inner loop. -/
theorem actual_native_log_polar_signed_annulus_flux
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M) (J : M→E→E)
    (F : NativeWholePlaneCRMap α R J) (l r : ℝ) (hlr : l≤r) :
    (∫ z in (Ioc l r×ˢ Ioc (0:ℝ) 1),
       actualHoferDensity α (F.u∘nativeHoferLogPolar) (F.a∘nativeHoferLogPolar)
         unitHoferCutoff.toFun z ∂(volume.prod volume)) =
      nativeHalfSliceAction α (F.u∘nativeHoferLogPolar) r-
        nativeHalfSliceAction α (F.u∘nativeHoferLogPolar) l := by
  let U := F.u∘nativeHoferLogPolar
  let a := F.a∘nativeHoferLogPolar
  have hU := F.smooth_u.comp native_hofer_log_polar_smooth.contMDiff
  have ha := F.smooth_a.comp native_hofer_log_polar_smooth
  have hSu (s : ℝ) : U (s,1)=U (s,0) := by
    change F.u (nativeHoferLogPolar (s,1))=F.u (nativeHoferLogPolar (s,0))
    simpa only [zero_add] using native_hofer_log_polar_seam F.u s 0
  have hSa (s : ℝ) : a (s,1)=a (s,0) := by
    change F.a (nativeHoferLogPolar (s,1))=F.a (nativeHoferLogPolar (s,0))
    simpa only [zero_add] using native_hofer_log_polar_seam F.a s 0
  rw [nativeHalfSliceAction_eq_unitFlux α U a]
  exact actual_hofer_cutoff_strip_boundary_flux α hα U hU a ha unitHoferCutoff.toFun
    unitHoferCutoff.smooth hSu hSa l r hlr

theorem actual_native_whole_plane_horizontal_density_eq_unit
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→E) (F : NativeWholePlaneCRMap α R J) (z : P) :
    nativeHalfHorizontalDensity α R J F.u z =
      actualHoferDensity α F.u F.a unitHoferCutoff.toFun z := by
  have h := actual_hofer_density_identity α hα R hR (J (F.u z)) F.u isOpen_univ F.smooth_u.contMDiffOn
    F.a (fun _=>1) z (mem_univ z) (F.smooth_a.differentiable (by simp) z)
    (differentiableAt_const (c:=(1:ℝ))) (F.equations z)
  simpa [nativeHalfHorizontalDensity,unitHoferCutoff] using h.symm

theorem actual_native_log_polar_outer_positive_signed_action
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ2 : ∀ (p : M) (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v))
    (hJ : ∀ p (v : E),Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hPatch : ∃ q : P,0<nativeHalfHorizontalDensity α R (fun p v=>J p v) F.u q) :
    ∃ r>0,0<nativeHalfSliceAction α (F.u∘nativeHoferLogPolar) r := by
  let Jv := fun (p : M) (v : E)=>J p v
  let U := F.u∘nativeHoferLogPolar
  let a := F.a∘nativeHoferLogPolar
  let A := nativeHalfSliceAction α U
  let W := actualHoferDensity α F.u F.a unitHoferCutoff.toFun
  let D := actualHoferDensity α U a unitHoferCutoff.toFun
  have hU := F.smooth_u.comp native_hofer_log_polar_smooth.contMDiff
  have ha := F.smooth_a.comp native_hofer_log_polar_smooth
  have hDC : Continuous D := continuous_iff_continuousAt.mpr (fun z=>
    actual_hofer_density_continuousAt α hα U isOpen_univ hU.contMDiffOn a unitHoferCutoff.toFun z
      (mem_univ z) ha.contDiffAt unitHoferCutoff.smooth.contDiffAt)
  have hWC : Continuous W := continuous_iff_continuousAt.mpr (fun z=>
    actual_hofer_density_continuousAt α hα F.u isOpen_univ F.smooth_u.contMDiffOn F.a unitHoferCutoff.toFun z
      (mem_univ z) F.smooth_a.contDiffAt unitHoferCutoff.smooth.contDiffAt)
  have hN (z : P) : 0≤D z :=
    actual_hofer_density_nonnegative α hα R hR (J (U z)) U isOpen_univ hU.contMDiffOn a
      unitHoferCutoff.toFun z (mem_univ z) (ha.differentiable (by simp) z)
      (unitHoferCutoff.smooth.differentiable (by simp) (a z))
      (actual_native_whole_plane_log_polar_equations α R hR J hJ2 F z)
      (unitHoferCutoff.lower _) (unitHoferCutoff.deriv_nonneg _) (hJ _)
  have hMon : Monotone A := by
    intro l r hl
    have hF := actual_native_log_polar_signed_annulus_flux α hα R Jv F l r hl
    change (∫ z in (Ioc l r×ˢ Ioc (0:ℝ) 1),D z ∂(volume.prod volume))=A r-A l at hF
    have hn : 0≤∫ z in (Ioc l r×ˢ Ioc (0:ℝ) 1),D z ∂(volume.prod volume) :=
      setIntegral_nonneg (measurableSet_Ioc.prod measurableSet_Ioc) (fun z _=>hN z)
    rw [hF] at hn
    exact sub_nonneg.mp hn
  obtain ⟨p,hP⟩ := hPatch
  have hWP : 0<W p := by
    change 0<actualHoferDensity α F.u F.a unitHoferCutoff.toFun p
    rw [←actual_native_whole_plane_horizontal_density_eq_unit α hα R hR Jv F p]
    exact hP
  have hSlit : Dense polarCoord.source := by
    have hAE : ∀ᵐ x ∂(volume : Measure P),x∈polarCoord.source :=
      polarCoord_source_ae_eq_univ.mono (fun x hx=>Eq.mpr hx (mem_univ x))
    exact Measure.dense_of_ae hAE
  obtain ⟨q,hQ,hWQ⟩ := hSlit.exists_mem_open (isOpen_lt continuous_const hWC) (⟨p,hWP⟩ : {x|0<W x}.Nonempty)
  rw [←native_hofer_log_polar_image] at hQ
  obtain ⟨z,hz,hzQ⟩ := hQ
  have hZ : 0<D z := by
    change 0<actualHoferDensity α (F.u∘nativeHoferLogPolar) (F.a∘nativeHoferLogPolar) unitHoferCutoff.toFun z
    rw [actual_hofer_native_log_polar_cutoff_density α hα R Jv F _ unitHoferCutoff.smooth z,hzQ]
    exact mul_pos (native_hofer_log_Jacobian_pos z) hWQ
  let l := z.1-1
  let r := max (1:ℝ) (z.1+1)
  have hlz : l<z.1 := by dsimp [l]; linarith
  have hzr : z.1<r := (by linarith : z.1<z.1+1).trans_le (le_max_right _ _)
  have hr0 : 0<r := zero_lt_one.trans_le (le_max_left _ _)
  have ht : z.2∈Ioo (0:ℝ) 1 := hz.2
  let S := Ioc l r×ˢ Ioc (0:ℝ) 1
  let μ := (volume : Measure ℝ).prod (volume : Measure ℝ)
  have hI : IntegrableOn D S μ :=
    (hDC.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  let V := {w : P|0<D w} ∩ (Ioo l r×ˢ Ioo (0:ℝ) 1)
  have hO : IsOpen V := (isOpen_lt continuous_const hDC).inter (isOpen_Ioo.prod isOpen_Ioo)
  have hNV : V.Nonempty := ⟨z,hZ,⟨hlz,hzr⟩,ht⟩
  have hM : 0<μ V := hO.measure_pos μ hNV
  have hSub : V⊆Function.support D∩S := fun w hw=>
    ⟨mem_support.mpr (ne_of_gt hw.1),⟨⟨hw.2.1.1,hw.2.1.2.le⟩,⟨hw.2.2.1,hw.2.2.2.le⟩⟩⟩
  have hIPos : 0<∫ z in S,D z ∂μ :=
    (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall hN) hI).mpr
      (hM.trans_le (measure_mono hSub))
  have hF := actual_native_log_polar_signed_annulus_flux α hα R Jv F l r (hlz.trans hzr).le
  change (∫ z in S,D z ∂μ)=A r-A l at hF
  rw [hF] at hIPos
  have hSh := actual_native_log_polar_shrinking_contact_action α R hR J hJ2 F
  have hlN : 0≤A l := le_of_tendsto hSh ((eventually_le_atBot l).mono (fun x hx=>hMon hx))
  exact ⟨r,hr0,by linarith⟩

#print axioms actual_native_log_polar_signed_annulus_flux
#print axioms actual_native_whole_plane_horizontal_density_eq_unit
#print axioms actual_native_log_polar_outer_positive_signed_action
end CannasHarness.Smooth.Ch11HoferEnergy
