import CannasHarness.Chapter11HoferNativeWholePlaneZeroHorizontalFlux
import CannasHarness.Chapter11HoferNativeZeroStripDensity

/-! A genuine finite-energy entire plane with no horizontal area
must be constant. The exponential weighted flux detects every
longitudinal derivative, even though the constant-one cutoff does
not. This eliminates the separate positive horizontal patch
premise from the given nonconstant plane to Reeb implication. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5800000
noncomputable section
open scoped ContDiff Manifold ENNReal Topology
open Set Function Filter MeasureTheory Manifold Bundle
namespace CannasHarness.Smooth.Ch11HoferEnergy
open Ch11HoferHalfStrip
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
local notation "TB" => TangentBundle IE M

theorem actual_finite_hofer_native_plane_zero_horizontal_exp_density_zero
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ2 : ∀ p (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v))
    (hJ : ∀ p (v : E),Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)<(∞ : ℝ≥0∞))
    (hH : ∀ q : P,nativeHalfHorizontalDensity α R (fun p v=>J p v) F.u q=0) :
    ∀ q,actualHoferDensity α F.u F.a Real.exp q=0 := by
  let Jv := fun (p : M) (v : E)=>J p v
  let U := F.u∘nativeHoferLogPolar
  let a := F.a∘nativeHoferLogPolar
  let D := actualHoferDensity α U a Real.exp
  let W := actualHoferDensity α F.u F.a Real.exp
  have hU : ContMDiff IP IE ∞ U := F.smooth_u.comp native_hofer_log_polar_smooth.contMDiff
  have ha : ContDiff ℝ ∞ a := F.smooth_a.comp native_hofer_log_polar_smooth
  have hSu (s : ℝ) : U (s,1)=U (s,0) := by
    change F.u (nativeHoferLogPolar (s,1))=F.u (nativeHoferLogPolar (s,0))
    simpa only [zero_add] using native_hofer_log_polar_seam F.u s 0
  have hSa (s : ℝ) : a (s,1)=a (s,0) := by
    change F.a (nativeHoferLogPolar (s,1))=F.a (nativeHoferLogPolar (s,0))
    simpa only [zero_add] using native_hofer_log_polar_seam F.a s 0
  have hDC : Continuous D := continuous_iff_continuousAt.mpr (fun z=>
    actual_hofer_density_continuousAt α hα U isOpen_univ hU.contMDiffOn a Real.exp z
      (mem_univ z) ha.contDiffAt Real.contDiff_exp.contDiffAt)
  have hWC : Continuous W := continuous_iff_continuousAt.mpr (fun z=>
    actual_hofer_density_continuousAt α hα F.u isOpen_univ F.smooth_u.contMDiffOn F.a Real.exp z
      (mem_univ z) F.smooth_a.contDiffAt Real.contDiff_exp.contDiffAt)
  have hN (z : P) : 0≤D z :=
    actual_hofer_density_nonnegative α hα R hR (J (U z)) U isOpen_univ hU.contMDiffOn a Real.exp z
      (mem_univ z) (ha.differentiable (by simp) z) Real.differentiableAt_exp
      (actual_native_whole_plane_log_polar_equations α R hR J hJ2 F z)
      (Real.exp_pos _).le (by rw [Real.deriv_exp]; exact (Real.exp_pos _).le) (hJ _)
  have hZ := actual_finite_native_plane_zero_horizontal_exp_flux_zero α hα R hR J hJ2 F hJ hE hH
  have hZ' (r : ℝ) : nativeCutoffEndFlux α U a Real.exp r=0 := hZ r
  have hStrip (l r : ℝ) (hlr : l≤r) :
      (∫ z in (Ioc l r×ˢ Ioc (0:ℝ) 1),D z ∂(volume.prod volume))=0 := by
    have h := actual_hofer_cutoff_strip_boundary_flux α hα U hU a ha Real.exp Real.contDiff_exp hSu hSa l r hlr
    rw [hZ' r,hZ' l,sub_self] at h
    exact h
  have hSlit : Dense polarCoord.source := by
    have hAE : ∀ᵐ x ∂(volume : Measure P),x∈polarCoord.source :=
      polarCoord_source_ae_eq_univ.mono (fun x hx=>Eq.mpr hx (mem_univ x))
    exact Measure.dense_of_ae hAE
  have hEqOn : EqOn W (fun _=>0) polarCoord.source := by
    intro q hq
    rw [←native_hofer_log_polar_image] at hq
    obtain ⟨z,hz,rfl⟩ := hq
    have hDz := native_zero_actual_strip_integrals_cont_nonnegative_density D hDC hN hStrip z hz
    change actualHoferDensity α (F.u∘nativeHoferLogPolar) (F.a∘nativeHoferLogPolar) Real.exp z=0 at hDz
    rw [actual_hofer_native_log_polar_cutoff_density α hα R Jv F Real.exp Real.contDiff_exp] at hDz
    exact (mul_eq_zero.mp hDz).resolve_left (native_hofer_log_Jacobian_pos z).ne'
  exact fun q=>congrFun (Continuous.ext_on hSlit hWC continuous_const hEqOn) q

theorem actual_finite_hofer_native_entire_plane_zero_horizontal_constant
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJ2 : ∀ p (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (hJPos : ∀ (p : M) (v : E),Form.eval₁ α p v=0→v≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)<(∞ : ℝ≥0∞))
    (hH : ∀ q : P,nativeHalfHorizontalDensity α R (fun p v=>J p v) F.u q=0) :
    ∀ x y : P, F.a x=F.a y ∧ F.u x=F.u y := by
  let Jv := fun (p : M) (v : E)=>J p v
  have hExp := actual_finite_hofer_native_plane_zero_horizontal_exp_density_zero α hα R hR J hJ2 F
    (native_horizontal_strict_J_nonnegative α J hJPos) hE hH
  have hDen (φ : ℝ→ℝ) (hφ : ContDiff ℝ ∞ φ) (q : P) :
      actualHoferDensity α F.u F.a φ q =
        deriv φ (F.a q)*((fderiv ℝ F.a q domainS)^2+(fderiv ℝ F.a q domainT)^2) := by
    have h := actual_hofer_density_identity α hα R hR (Jv (F.u q)) F.u isOpen_univ F.smooth_u.contMDiffOn
      F.a φ q (mem_univ q) (F.smooth_a.differentiable (by simp) q) (hφ.differentiable (by simp) (F.a q))
      (F.equations q)
    change _=_+φ (F.a q)*nativeHalfHorizontalDensity α R Jv F.u q at h
    rwa [hH,mul_zero,add_zero] at h
  have hSq (q : P) : (fderiv ℝ F.a q domainS)^2+(fderiv ℝ F.a q domainT)^2=0 := by
    have h := hDen Real.exp Real.contDiff_exp q
    rw [hExp,Real.deriv_exp] at h
    exact (mul_eq_zero.mp h.symm).resolve_left (Real.exp_pos _).ne'
  have hEach (c : AdmissibleHoferCutoff) (q : P) : actualHoferDensity α F.u F.a c.toFun q=0 := by
    rw [hDen _ c.smooth,hSq,mul_zero]
  have h0 : actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)=0 := by
    apply le_antisymm _ bot_le
    apply iSup_le
    intro c
    simp [hEach c]
  have h := actual_hofer_supremum_zero_constant_on_preconnected α hα R hR Jv F.u
    isOpen_univ isPreconnected_univ F.smooth_u.contMDiffOn F.a F.smooth_a.contDiffOn
    (fun q _=>F.equations q) (fun p=>map_zero (J p)) hJPos h0
  exact fun x y=>h x (mem_univ x) y (mem_univ y)

/-- A given nonconstant true finite-energy plane supplies the
positive horizontal patch itself and produces a genuine orbit. -/
theorem actual_finite_hofer_native_given_nonconstant_entire_plane_reeb_orbit
    [T2Space M] [CompactSpace M] [FiniteDimensional ℝ E]
    (α : Form E M 1) (hα : α.IsSmooth) (R : SmoothVectorField E M)
    (hR : IsReebVectorField α R) (J : M→E→L[ℝ]E)
    (hJC : Continuous (fun w : TB=>(⟨w.proj,J w.proj w.2⟩ : TB)))
    (hJ2 : ∀ (p : M) (v : E),Form.eval₁ α p v=0→J p (J p v)=-v)
    (hJPos : ∀ (p : M) (v : E),Form.eval₁ α p v=0→v≠0→
      0<Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (F : NativeWholePlaneCRMap α R (fun p v=>J p v))
    (hE : actualOpenDomainHoferEnergy α F.u F.a (univ:Set P)<(∞ : ℝ≥0∞))
    (hNC : ∃ x y : P,(F.a x,F.u x)≠(F.a y,F.u y)) :
    ∃ (L : ℝ) (η : ℝ→M),0<L ∧
      Tendsto (nativeHalfSliceAction α (F.u∘nativeHoferLogPolar)) atTop (𝓝 L) ∧
      IsMIntegralCurve (I:=IE) η R.atPoint ∧ Function.Periodic η L ∧ (∃ t,η t≠η 0) := by
  let H := nativeHalfHorizontalDensity α R (fun p v=>J p v) F.u
  have hPatch : ∃ q : P,0<H q := by
    by_contra! h
    have h0 (q : P) : H q=0 := by
      apply le_antisymm (h q)
      exact native_horizontal_strict_J_nonnegative α J hJPos (F.u q) _
        (reebProjection_in_contact_plane α R hR (F.u q) _)
    obtain ⟨x,y,hxy⟩ := hNC
    have hF := actual_finite_hofer_native_entire_plane_zero_horizontal_constant α hα R hR J hJ2 hJPos F hE h0 x y
    exact hxy (Prod.ext hF.1 hF.2)
  exact actual_finite_hofer_native_given_plane_horizontal_patch_reeb_orbit α hα R hR J hJC hJ2 hJPos F hE hPatch

#print axioms actual_finite_hofer_native_plane_zero_horizontal_exp_density_zero
#print axioms actual_finite_hofer_native_entire_plane_zero_horizontal_constant
#print axioms actual_finite_hofer_native_given_nonconstant_entire_plane_reeb_orbit
end CannasHarness.Smooth.Ch11HoferEnergy
