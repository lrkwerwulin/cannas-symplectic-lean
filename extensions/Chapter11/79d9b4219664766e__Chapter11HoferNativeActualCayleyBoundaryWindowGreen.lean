import CannasHarness.Chapter11HoferNativeCayleyWindowKernelTails
import CannasHarness.Chapter11HoferNativeOriginalHarmonicBoundaryAreaPairing
import CannasHarness.Chapter11HoferNativeCayleyInwardFixedInverseWindow

/-! For every sufficiently fine actual original row, the true
source-circle contact action tested by the moving Cayley window
equals the literal weighted horizontal area on the whole open
left. Both the original signed Green identity and the original
Cayley Jacobian are applied before taking any limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1500000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_Cayley_whole_horizontal_row_data
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (H₀ : ℝ) (n : ℕ) :
    let d := nativeHoferBishopSameCayleyUnitDensity F b ρ H₀ n
    let U := nativeHoferCROpenLeft
    let Λ := nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r
    ContinuousOn d U ∧ (∀ z∈U,0≤d z) ∧
      (∫⁻ z in U,ENNReal.ofReal (d z) ∂volume)=Λ univ := by
  let q := nativeCayleyRadialDir (b n)
  let T := nativeCayleyDiskChart r (ρ n) q
  let d := nativeHoferBishopSameCayleyUnitDensity F b ρ H₀ n
  let U := nativeHoferCROpenLeft
  let D := nativeHoferRoundDisk r
  let u := nativeHoferBishopCayleyProjection F b ρ n
  let a := nativeHoferBishopCayleyFixedHeight F b ρ H₀ n
  let H := nativeHoferBishopOriginalHorizontal F n
  let Λ := nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r
  have hq : ‖q‖=1 := native_cayley_radial_dir_unit _
  have hU := native_hofer_CR_open_left_isOpen
  have hSub : U⊆{z : P|z.1≤0} := fun z hz=>(show z.1<0 from hz).le
  obtain ⟨hu,ha⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left F hr b ρ H₀ hρ n
  obtain ⟨_hI,hN⟩ := actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hPos n
  have hL : U⊆{z : P|z.1<0} := Subset.rfl
  have hImage : T '' U=D := (native_cayley_cartesian_bijective_open hr (hρ n) q hq).image_eq
  refine ⟨?_,?_,?_⟩
  · intro z hz
    exact (actual_hofer_density_continuousAt α hα u hU (hu.mono hSub) a unitHoferCutoff.toFun z hz
      ((ha.mono hSub z hz).contDiffAt (hU.mem_nhds hz)) unitHoferCutoff.smooth.contDiffAt).continuousWithinAt
  · intro z hz
    have hzL : z.1<0 := hz
    have ht : T z∈D := (native_cayley_cartesian_bijective_open hr (hρ n) q hq).mapsTo hzL
    change 0≤d z
    rw [show d z=nativeCayleyChartJacobian r (ρ n) q z*H (T z) from
      actual_native_bishop_Cayley_horizontal_density_jacobian F hr hα hX b ρ hρ H₀ n z hzL]
    exact mul_nonneg (native_cayley_chart_actual_jacobian hr (hρ n) hq z hzL.le).2.le (hN _ ht)
  · have he := (actual_native_bishop_Cayley_horizontal_area_exact_image F hr hα hX hPos b ρ hρ H₀ n
        (S:=U) hU.measurableSet hL).2.2
    change (∫⁻ z in U,ENNReal.ofReal (d z) ∂volume)=ENNReal.ofReal (∫ y in T '' U,H y) at he
    rw [hImage] at he
    change (∫⁻ z in U,ENNReal.ofReal (d z) ∂volume)=Λ univ
    exact he.trans (by
      simpa only [univ_inter,Λ,H,nativeHoferBishopOriginalHorizontal] using
        (actual_native_bishop_original_disk_horizontal_area_measure_subdomain F hr hα hX hPos n univ
          MeasurableSet.univ).2.symm)

theorem actual_native_bishop_moving_harmonic_boundary_window_exact_pairing
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (H₀ : ℝ) (n : ℕ)
    {R : ℝ} (hR : 0<R) (hSmall : nativeCayleyScale r (ρ n)*R<1) :
    let q := nativeCayleyRadialDir (b n)
    let f := nativeHoferOriginalCayleyHarmonicWindow r (ρ n) q R
    let μ := nativeHoferOriginalCircleContactMeasure α (F.projection n) (nativeHoferOriginalCayleySeamArc r (ρ n) q)
    (∫ x,f x ∂μ)=
      (∫⁻ z in nativeHoferCROpenLeft,ENNReal.ofReal (nativeHoferCayleyHarmonicWindow R z*
        nativeHoferBishopSameCayleyUnitDensity F b ρ H₀ n z) ∂volume).toReal := by
  let q := nativeCayleyRadialDir (b n)
  let f := nativeHoferOriginalCayleyHarmonicWindow r (ρ n) q R
  let w := nativeHoferOriginalCayleyWindowSmooth r (ρ n) q R
  let μ := nativeHoferOriginalCircleContactMeasure α (F.projection n) (nativeHoferOriginalCayleySeamArc r (ρ n) q)
  let D := nativeHoferRoundDisk r
  let U := nativeHoferCROpenLeft
  let T := nativeCayleyDiskChart r (ρ n) q
  let H := nativeHoferBishopOriginalHorizontal F n
  let d := nativeHoferBishopSameCayleyUnitDensity F b ρ H₀ n
  let Λ := nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r
  have hq : ‖q‖=1 := native_cayley_radial_dir_unit _
  have hD := (native_hofer_round_disk_isOpen r).measurableSet
  obtain ⟨hf,hEq,hOpen,hClosed,hs,hLap⟩ :=
    native_hofer_original_cayley_window_continuous_harmonic_data hr (hρ n) hR hq hSmall
  have hGreen : (∫ x,f x ∂Λ)=∫ x,f x ∂μ :=
    actual_native_bishop_original_harmonic_test_integrals_equal F hr hα hX hJJ hPos n (b n) (hρ n)
      f w hf hEq hOpen hClosed hs hLap
  have hF (y : P) (hy : y∈D) : 0≤f y := by
    obtain ⟨z,hz,rfl⟩ := (native_cayley_cartesian_bijective_open hr (hρ n) q hq).surjOn hy
    change f (T z)≥0
    have hEval : f (T z)=nativeHoferCayleyHarmonicWindow R z :=
      native_hofer_original_cayley_window_exact_pullback hr (hρ n) hR hq hSmall z (show z.1<0 from hz).le
    rw [hEval]
    exact (native_hofer_cayley_harmonic_window_bounds hR z (show z.1<0 from hz).le).1
  have hAE : ∀ᵐ y ∂Λ,y∈D := by
    apply ae_iff.mpr
    change ((volume : Measure P).restrict D).withDensity (fun x=>ENNReal.ofReal (H x)) Dᶜ=0
    rw [withDensity_apply _ hD.compl,Measure.restrict_restrict hD.compl,compl_inter_self,
      Measure.restrict_empty,lintegral_zero_measure]
  have hI := (actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hPos n).1
  have hCV := native_cayley_chart_lintegral_round_disk hr (hρ n) hq
    (fun y=>ENNReal.ofReal (H y)*ENNReal.ofReal (f y))
  have hArea : (∫⁻ z in U,ENNReal.ofReal (nativeHoferCayleyHarmonicWindow R z*d z) ∂volume)=
      ∫⁻ y in D,ENNReal.ofReal (H y)*ENNReal.ofReal (f y) ∂volume := by
    refine (setLIntegral_congr_fun native_hofer_CR_open_left_isOpen.measurableSet (fun z hz=>?_)).trans hCV
    have hzL : z.1<0 := hz
    have hP : f (T z)=nativeHoferCayleyHarmonicWindow R z :=
      native_hofer_original_cayley_window_exact_pullback hr (hρ n) hR hq hSmall z hzL.le
    have hJ : d z=nativeCayleyChartJacobian r (ρ n) q z*H (T z) :=
      actual_native_bishop_Cayley_horizontal_density_jacobian F hr hα hX b ρ hρ H₀ n z hzL
    have hφ := (native_hofer_cayley_harmonic_window_bounds hR z hzL.le).1
    have hJac := (native_cayley_chart_actual_jacobian hr (hρ n) hq z hzL.le).2.le
    rw [hJ,ENNReal.ofReal_mul hφ,ENNReal.ofReal_mul hJac,←hP]
    ac_rfl
  change (∫ x,f x ∂μ)=(∫⁻ z in U,ENNReal.ofReal (nativeHoferCayleyHarmonicWindow R z*d z) ∂volume).toReal
  rw [←hGreen,integral_eq_lintegral_of_nonneg_ae (hAE.mono hF) hf.aestronglyMeasurable,hArea]
  change (∫⁻ x,ENNReal.ofReal (f x) ∂((volume:Measure P).restrict D).withDensity
    (fun y=>ENNReal.ofReal (H y))).toReal=_
  have hM : AEMeasurable (fun y=>ENNReal.ofReal (H y)) ((volume : Measure P).restrict D) :=
    hI.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hfM : AEMeasurable (fun y=>ENNReal.ofReal (f y)) ((volume : Measure P).restrict D) :=
    hf.measurable.aemeasurable.ennreal_ofReal
  exact congrArg ENNReal.toReal (lintegral_withDensity_eq_lintegral_mul₀ hM hfM)

#print axioms actual_native_bishop_Cayley_whole_horizontal_row_data
#print axioms actual_native_bishop_moving_harmonic_boundary_window_exact_pairing
end CannasHarness.Smooth.Ch11HoferNativeBubble
