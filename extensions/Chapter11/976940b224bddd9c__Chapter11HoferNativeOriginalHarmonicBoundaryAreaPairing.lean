import CannasHarness.Chapter11HoferNativeBishopAngleStieltjesActualCircleAtom
import CannasHarness.Chapter11HoferNativeRoundDiskDirichletGreen
import CannasHarness.Chapter11HoferNativeBishopOriginalRoundOutwardFlux
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! The same actual source-circle contact law and the actual original
horizontal area law agree on any one harmonic test of the true disk.
The test is allowed a bounded continuous global extension, without
imposing harmonicity or smoothness outside the original closed disk. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 24000000
set_option synthInstance.maxHeartbeats 1450000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "IR" => 𝓘(ℝ,ℝ)
local notation "k" => nativeHoferTurn
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

def nativeHoferOriginalDiskHorizontalAreaMeasure
    (α : Form E M 1) (X : SmoothVectorField E M) (J : M→E→L[ℝ]E)
    (u : P→M) (r : ℝ) : Measure P :=
  ((volume : Measure P).restrict (nativeHoferRoundDisk r)).withDensity
    (fun x=>ENNReal.ofReal (nativeHalfHorizontalDensity α X (fun p w=>J p w) u x))

theorem actual_native_bishop_original_disk_horizontal_area_measure_subdomain
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (n : ℕ) (V : Set P) (hV : MeasurableSet V) :
    let f := nativeHalfHorizontalDensity α X (fun p w=>J p w) (F.projection n)
    let Λ := nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r
    0≤(∫ y in V∩nativeHoferRoundDisk r,f y) ∧
    Λ V=ENNReal.ofReal (∫ y in V∩nativeHoferRoundDisk r,f y) := by
  let f := nativeHalfHorizontalDensity α X (fun p w=>J p w) (F.projection n)
  let B := nativeHoferRoundDisk r
  let W := V∩B
  have hm := (native_hofer_round_disk_isOpen r).measurableSet
  obtain ⟨hI,hN⟩ :=
    actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hPos n
  have hW : MeasurableSet W := hV.inter hm
  have hN' : 0≤ᵐ[(volume : Measure P).restrict W] f :=
    (ae_restrict_iff' hW).mpr (Eventually.of_forall fun x hx=>hN x hx.2)
  refine ⟨integral_nonneg_of_ae hN',?_⟩
  change ((volume : Measure P).restrict B).withDensity (fun x=>ENNReal.ofReal (f x)) V=
    ENNReal.ofReal (∫ x in W,f x)
  rw [withDensity_apply _ hV,Measure.restrict_restrict hV,
    ofReal_integral_eq_lintegral_ofReal (hI.mono_set inter_subset_right) hN']

theorem actual_native_bishop_original_disk_horizontal_area_measure_whole_cap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hK : IsCompact K) (hKU : K⊆U) (n : ℕ) :
    let Λ := nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r
    let C := nativeFixedCharacteristicContactArea α ι K
    0≤C ∧ IsFiniteMeasure Λ ∧ Λ univ=ENNReal.ofReal (nativeDiskSignedBoundaryAction α (F.projection n) r) ∧
      Λ univ≤ENNReal.ofReal C := by
  let Λ := nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r
  let C := nativeFixedCharacteristicContactArea α ι K
  let f := nativeHalfHorizontalDensity α X (fun p w=>J p w) (F.projection n)
  let B := nativeHoferRoundDisk r
  have hM : Λ univ=ENNReal.ofReal (∫ y in B,f y) := by
    simpa only [univ_inter,Λ,B,f] using
      (actual_native_bishop_original_disk_horizontal_area_measure_subdomain F hr hα hX hPos n univ MeasurableSet.univ).2
  have hB := (actual_native_disk_cutoff_real_stokes α hα (F.projection n) (F.height n)
    (F.isOpen_neighborhood n) (F.projection_smooth n) (F.height_smooth n) r hr
    (F.roundClosed_subset n) (F.boundaryHeight n) (F.disk_constant_height n) unitHoferCutoff).2
  have hEq : (∫ y in B,f y)=nativeDiskSignedBoundaryAction α (F.projection n) r := by
    rw [setIntegral_congr_fun (native_hofer_round_disk_isOpen r).measurableSet
      (fun y hy=>actual_native_bishop_original_disk_horizontal_eq_unit_density F hα hX n y hy)]
    simpa only [unitHoferCutoff,one_mul] using hB
  obtain ⟨hC,hCfin,hCrows⟩ := actual_native_characteristic_bishop_original_budget F hr hα hX hPos hU hι hK hKU
  have hM' := hM.trans (congrArg ENNReal.ofReal hEq)
  have hCap : Λ univ≤ENNReal.ofReal C :=
    hM'.le.trans (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hCrows n).2.1))
  exact ⟨hC,⟨hCap.trans_lt hCfin⟩,hM',hCap⟩

theorem actual_native_bishop_original_fixed_angle_density_is_outward_flux
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r) (hα : α.IsSmooth)
    (n : ℕ) (t : ℝ) :
    nativeHoferOriginalAngleContactDensity α (F.projection n) r t=
      (k*r)*nativeHoferOriginalOutwardHeightJet r (F.height n) (nativeHoferCircle r t) := by
  let x := nativeHoferCircle r t
  let ν := nativeHoferRoundOutwardUnit r x
  have hx : x∈nativeRoundBoundary r := native_hofer_circle_radius_sq r t
  have hIn : x∈F.neighborhood n := F.roundClosed_subset n (native_hofer_circle_in_closed_disk r t)
  have hVel : nativeHoferCircleVelocity r t=(k*r) • nativeHoferQuarterTurn ν := by
    change nativeHoferQuarterTurn (k • x)=(k*r) • nativeHoferQuarterTurn (r⁻¹ • x)
    apply Prod.ext
    · change -(k*x.2)=(k*r)*(-(r⁻¹*x.2))
      field_simp [hr.ne']
    · change k*x.1=(k*r)*(r⁻¹*x.1)
      field_simp [hr.ne']
  change Form.eval₁ α (F.projection n x) (mfderiv IR IE (F.projection n∘nativeHoferCircle r) t (1:ℝ))=
    (k*r)*nativeHoferOriginalOutwardHeightJet r (F.height n) x
  rw [native_hofer_disk_boundary_actual_column (F.projection n) (F.isOpen_neighborhood n)
    (F.projection_smooth n) r t hIn,hVel]
  let C : P→L[ℝ]ℝ := (nativeHoferContactCovector α (F.projection n x)).comp
    (nativeCharacteristicDiskDerivative (E:=E) (F.projection n) x)
  have hC (v : P) : C v=Form.eval₁ α (F.projection n x) (mfderiv IP IE (F.projection n) x v) :=
    native_hofer_contact_covector_apply _ _ _
  change Form.eval₁ α (F.projection n x) (mfderiv IP IE (F.projection n) x ((k*r) • nativeHoferQuarterTurn ν))=
    (k*r)*fderiv ℝ (F.height n) x ν
  rw [←hC,map_smul,smul_eq_mul,hC,←actual_native_bishop_signed_real_identity_on_original_circle F hr hα n x ν hx]

theorem actual_native_bishop_original_harmonic_test_integrals_equal
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    (n : ℕ) (b : P) {ρ : ℝ} (hρ : 0<ρ)
    (v w : P→ℝ) (hv : Continuous v) (hEq : EqOn v w (nativeHoferRoundClosedDisk r))
    {U : Set P} (hU : IsOpen U) (hDU : nativeHoferRoundClosedDisk r⊆U)
    (hw : ContDiffOn ℝ ∞ w U) (hΔ : ∀ x∈nativeHoferRoundDisk r,nativeCylinderLaplacian w x=0) :
    let μ := nativeHoferOriginalCircleContactMeasure α (F.projection n)
      (nativeHoferOriginalCayleySeamArc r ρ (nativeCayleyRadialDir b))
    let Λ := nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r
    (∫ x,v x ∂Λ)=∫ x,v x ∂μ := by
  let e := nativeHoferOriginalCayleySeamArc r ρ (nativeCayleyRadialDir b)
  let μ := nativeHoferOriginalCircleContactMeasure α (F.projection n) e
  let Λ := nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r
  let D := nativeHoferRoundDisk r
  let H := nativeHalfHorizontalDensity α X (fun p w=>J p w) (F.projection n)
  let d := nativeHoferOriginalAngleContactDensity α (F.projection n) r
  let ν := nativeHoferFixedAngleActionMeasure α (F.projection n) r
  let γ := nativeHoferCircle r
  have hγ : Continuous γ := continuous_iff_continuousAt.mpr fun t=>
    (native_hofer_circle_velocity_hasDerivAt r t).continuousAt
  have hμ : μ=Measure.map γ ν :=
    actual_native_original_Cayley_contact_measure_eq_fixed_angle_measure α hα (F.projection n)
      (F.isOpen_neighborhood n) (F.projection_smooth n) hr hρ (F.roundClosed_subset n)
      (nativeCayleyRadialDir b) (native_cayley_radial_dir_unit b)
  have hCm := (actual_native_fixed_angle_contact_density_continuous_periodic α hα (F.projection n)
    (F.isOpen_neighborhood n) (F.projection_smooth n) r (F.roundClosed_subset n)).1
  obtain ⟨hHi,hHN⟩ := actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hPos n
  have hL : (∫ x,v x ∂Λ)=∫ x in D,v x*H x := by
    change (∫ x,v x ∂((volume : Measure P).restrict D).withDensity
      (fun x=>ENNReal.ofReal (H x)))=_
    rw [integral_withDensity_eq_integral_toReal_smul₀ hHi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall (fun _=>ENNReal.ofReal_lt_top)) v]
    apply integral_congr_ae
    have hh : ∀ᵐ x ∂((volume : Measure P).restrict D),x∈D :=
      ae_restrict_mem (native_hofer_round_disk_isOpen r).measurableSet
    filter_upwards [hh] with x hx
    rw [ENNReal.toReal_ofReal (hHN x hx),smul_eq_mul,mul_comm]
  have hI : (∫ x,v x ∂μ)=∫ t in (0:ℝ)..1,v (γ t)*d t := by
    rw [hμ,integral_map hγ.measurable.aemeasurable hv.aestronglyMeasurable]
    change (∫ t,(v∘γ) t ∂((volume : Measure ℝ).restrict (Ioc 0 1)).withDensity
      (fun t=>ENNReal.ofReal (d t)))=_
    have hCd : Continuous d := hCm
    rw [integral_withDensity_eq_integral_toReal_smul hCd.measurable.ennreal_ofReal
      (Eventually.of_forall fun _=>ENNReal.ofReal_lt_top) (v∘γ),
      intervalIntegral.integral_of_le (zero_le_one : (0:ℝ)≤1)]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (show MeasurableSet (Ioc (0:ℝ) 1) from measurableSet_Ioc)] with t ht
    have hNd := actual_native_bishop_fixed_angle_contact_density_nonnegative F hr hα hX hJJ hPos n t
      (Ioc_subset_Icc_self ht)
    rw [ENNReal.toReal_ofReal hNd,smul_eq_mul,Function.comp_apply,mul_comm]
  have hSt := (actual_native_bishop_round_disk_dirichlet_green_for_smooth_harmonic_test
    F hr hα hX n w hU hDU hw hΔ).2
  change (∫ x,v x ∂Λ)=∫ x,v x ∂μ
  rw [hL,hI,setIntegral_congr_fun (native_hofer_round_disk_isOpen r).measurableSet
    (show EqOn (fun x=>v x*H x) (fun x=>w x*H x) D from
      fun x hx=>congrArg (fun y=>y*H x) (hEq (native_hofer_round_disk_subset_closed r hx))),
    hSt,←intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro t _
  have hMap := hEq (native_hofer_circle_in_closed_disk r t)
  have hd : d t=(k*r)*nativeHoferOriginalOutwardHeightJet r (F.height n) (γ t) :=
    actual_native_bishop_original_fixed_angle_density_is_outward_flux F hr hα n t
  change (k*r)*(w (γ t)*nativeHoferOriginalOutwardHeightJet r (F.height n) (γ t))=
    v (γ t)*d t
  rw [hd,show v (γ t)=w (γ t) from hMap]
  ring

#print axioms actual_native_bishop_original_disk_horizontal_area_measure_subdomain
#print axioms actual_native_bishop_original_disk_horizontal_area_measure_whole_cap
#print axioms actual_native_bishop_original_fixed_angle_density_is_outward_flux
#print axioms actual_native_bishop_original_harmonic_test_integrals_equal
end CannasHarness.Smooth.Ch11HoferNativeBubble

