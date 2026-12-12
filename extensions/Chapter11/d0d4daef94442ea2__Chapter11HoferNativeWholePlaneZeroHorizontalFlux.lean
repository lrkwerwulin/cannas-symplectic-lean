import CannasHarness.Chapter11HoferNativeZeroActionUpperHeight
import CannasHarness.Chapter11HoferNativeExponentialContactFlux
import CannasHarness.Chapter11HoferNativeGivenPlaneReebOrbit

/-! A genuine entire plane with no horizontal area has zero signed
action on every logarithmic circle. A finite-energy outer end of
that plane has bounded upper height, so exact exponential weighted
flux also vanishes on every logarithmic circle. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Function Filter MeasureTheory
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "IP" => 𝓘(ℝ,P)

theorem actual_native_hofer_zero_horizontal_has_zero_log_signed_action
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ2 : ∀ p (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v))
    (hH : ∀ q : P,nativeHalfHorizontalDensity α R (fun p v=>J p v) F.u q=0) :
    ∀ s,nativeHalfSliceAction α (F.u∘nativeHoferLogPolar) s=0 := by
  let Jv := fun (p : M) (v : E)=>J p v
  let U := F.u∘nativeHoferLogPolar
  let a := F.a∘nativeHoferLogPolar
  let A := nativeHalfSliceAction α U
  let D := actualHoferDensity α U a unitHoferCutoff.toFun
  have hD (z : P) : D z=0 := by
    change actualHoferDensity α (F.u∘nativeHoferLogPolar) (F.a∘nativeHoferLogPolar) unitHoferCutoff.toFun z=0
    rw [actual_hofer_native_log_polar_cutoff_density α hα R Jv F _ unitHoferCutoff.smooth,
      ←actual_native_whole_plane_horizontal_density_eq_unit α hα R hR Jv F,hH,mul_zero]
  have hEq (l r : ℝ) (hlr : l≤r) : A r=A l := by
    have h := actual_native_log_polar_signed_annulus_flux α hα R Jv F l r hlr
    change (∫ z in (Ioc l r×ˢ Ioc (0:ℝ) 1),D z ∂(volume.prod volume))=A r-A l at h
    simp only [hD,integral_zero] at h
    exact sub_eq_zero.mp h.symm
  have hA (s : ℝ) : A s=A 0 := by
    rcases le_total s 0 with h | h
    · exact (hEq s 0 h).symm
    · exact hEq 0 s h
  have hS := actual_native_log_polar_shrinking_contact_action α R hR J hJ2 F
  have hA0 : A 0=0 := tendsto_nhds_unique
    (tendsto_const_nhds : Tendsto (fun _ : ℝ=>A 0) atBot (𝓝 (A 0))) (hS.congr hA)
  exact fun s=>(hA s).trans hA0

theorem actual_finite_native_plane_zero_horizontal_exp_flux_zero
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ2 : ∀ p (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v))
    (hJ : ∀ p (v : E),Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)<(∞ : ℝ≥0∞))
    (hH : ∀ q : P,nativeHalfHorizontalDensity α R (fun p v=>J p v) F.u q=0) :
    ∀ s,nativeCutoffEndFlux α (F.u∘nativeHoferLogPolar) (F.a∘nativeHoferLogPolar) Real.exp s=0 := by
  let Jv := fun (p : M) (v : E)=>J p v
  let U := F.u∘nativeHoferLogPolar
  let a := F.a∘nativeHoferLogPolar
  let G := nativeWholePlaneOuterLogCylinder α R hR J hJ2 F
  let W := nativeCutoffEndFlux α U a Real.exp
  let B := nativeHalfLongitudinalMean (Real.exp∘a)
  let K := nativeHalfAngularMaximum a 1
  have hU : ContMDiff IP IE ∞ U := F.smooth_u.comp native_hofer_log_polar_smooth.contMDiff
  have ha : ContDiff ℝ ∞ a := F.smooth_a.comp native_hofer_log_polar_smooth
  have hSu (s : ℝ) : U (s,1)=U (s,0) := by
    change F.u (nativeHoferLogPolar (s,1))=F.u (nativeHoferLogPolar (s,0))
    simpa only [zero_add] using native_hofer_log_polar_seam F.u s 0
  have hSa (s : ℝ) : a (s,1)=a (s,0) := by
    change F.a (nativeHoferLogPolar (s,1))=F.a (nativeHoferLogPolar (s,0))
    simpa only [zero_add] using native_hofer_log_polar_seam F.a s 0
  have hRight : actualOpenDomainHoferEnergy α G.u G.a halfStripBand<(∞ : ℝ≥0∞) :=
    (actual_hofer_native_outer_log_polar_energy_le_plane α hα R Jv F).trans_lt hE
  have hA := actual_native_hofer_zero_horizontal_has_zero_log_signed_action α hα R hR J hJ2 F hH
  have hK : ∀ s≥1,∀ t : ℝ,a (s,t)≤K :=
    actual_finite_hofer_zero_action_half_cylinder_upper_height α hα R hR Jv G hJ
      (fun s _=>native_hofer_log_polar_seam F.a s) hRight (fun s _=>hA s)
  have hC (s : ℝ) (hs : 1≤s) : B s≤Real.exp K := by
    have hS : Continuous (fun t : ℝ=>Real.exp (a (s,t))) :=
      Real.continuous_exp.comp (ha.continuous.comp (continuous_const.prodMk continuous_id))
    have h := intervalIntegral.integral_mono_on (μ:=volume) zero_le_one (hS.intervalIntegrable _ _)
      intervalIntegrable_const (fun t _=>Real.exp_le_exp.mpr (hK s hs t))
    rw [intervalIntegral.integral_const,sub_zero,one_smul] at h
    exact h
  have hMon : Monotone W :=
    actual_hofer_cutoff_end_flux_monotone α hα R hR Jv U hU a ha Real.exp Real.contDiff_exp
      hSu hSa (actual_native_whole_plane_log_polar_equations α R hR J hJ2 F)
      (fun x=>(Real.exp_pos x).le) (fun x=>by rw [Real.deriv_exp]; exact (Real.exp_pos x).le) hJ
  have h0 := actual_native_log_polar_shrinking_exp_contact_flux α R hR J hJ2 F
  have hDer (s : ℝ) (hs : 1≤s) : HasDerivAt B (W s) s :=
    actual_native_exp_mean_has_derivative_weighted_flux α R Jv G s (zero_lt_one.trans_le hs)
  exact native_nondecreasing_zero_initial_flux_bounded_outer_primitive W B hMon h0 hDer (Real.exp K) hC

#print axioms actual_native_hofer_zero_horizontal_has_zero_log_signed_action
#print axioms actual_finite_native_plane_zero_horizontal_exp_flux_zero
end CannasHarness.Smooth.Ch11HoferEnergy
