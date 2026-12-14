import CannasHarness.Chapter11HoferNativeMovingExteriorPeakBounds
import CannasHarness.Chapter11HoferNativeOriginalHarmonicBoundaryAreaPairing

/-! A single-row Green inequality at its original moving seam. For each
row the nonnegative boundary action and original horizontal area are
paired with the very same moving harmonic peak. This proof does not
pass a moving test through a weak limit. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 21500000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Filter Function Manifold MeasureTheory Metric Topology
open scoped ContDiff Manifold Topology ENNReal
namespace CannasHarness.Smooth.Ch11HoferNativeBubble
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBoundary Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_original_arc_controls_same_scale_horizontal_area
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {U : Set P} (hU : IsOpen U) (hι : ContMDiffOn IP IE ∞ ι U)
    (hK : IsCompact K) (hKU : K⊆U)
    (n : ℕ) (b : P) {ρ : ℝ} (hρ : 0<ρ)
    {ε a ℓ : ℝ} (hε : 0≤ε) (ha : 0<a) (hℓ : 2≤ℓ) :
    let e := nativeHoferOriginalCayleySeamArc r ρ (nativeCayleyRadialDir b)
    let C := nativeFixedCharacteristicContactArea α ι K
    let H := nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection n)
    (a/(a+4*ε))^2*nativeHoferOriginalArcContactAction α (F.projection n) e ε≤
      (∫ x in ball (e 0) (ℓ*(a*ρ))∩nativeHoferRoundDisk r,H x)+(6/ℓ)*C := by
  let q := nativeCayleyRadialDir b
  let e := nativeHoferOriginalCayleySeamArc r ρ q
  let p := e 0
  let D := nativeHoferRoundDisk r
  let V := ball p (ℓ*(a*ρ))
  let Γ := e '' Icc (-ε) ε
  let C := nativeFixedCharacteristicContactArea α ι K
  let H := nativeHalfHorizontalDensity α X (fun y v=>J y v) (F.projection n)
  let μ := nativeHoferOriginalCircleContactMeasure α (F.projection n) e
  let Λ := nativeHoferOriginalDiskHorizontalAreaMeasure α X J (F.projection n) r
  let z := nativeHoferMovingExteriorPole r (a*ρ) p
  let v := nativeHoferExteriorClosedDiskPeak r z
  let w := fun y=>nativeHoferExteriorPeakCoefficient r z*nativeHoferExteriorDiskTest z y
  let c := (a/(a+4*ε))^2
  let κ := 6/ℓ
  have hκ : 0≤κ := div_nonneg (by norm_num) (by linarith)
  obtain ⟨hC,hΛfin,_,hCap⟩ :=
    actual_native_bishop_original_disk_horizontal_area_measure_whole_cap F hr hα hX hPos hU hι hK hKU n
  letI : IsFiniteMeasure Λ := hΛfin
  obtain ⟨hμfin,_,_,hArcMass⟩ :=
    actual_native_bishop_original_circle_contact_measure F hr hα hX hJJ hPos n b hρ
  letI : IsFiniteMeasure μ := hμfin
  obtain ⟨he,_,hDensity,_⟩ :=
    actual_native_bishop_original_circle_contact_density F hr hα hX hJJ hPos n b hρ
  have hΓ : MeasurableSet Γ := (isCompact_Icc.image he).isClosed.measurableSet
  have hAction : 0≤nativeHoferOriginalArcContactAction α (F.projection n) e ε :=
    intervalIntegral.integral_nonneg_of_forall (by linarith) hDensity
  have hMass : μ.real Γ=nativeHoferOriginalArcContactAction α (F.projection n) e ε := by
    rw [measureReal_def,show μ Γ=ENNReal.ofReal
      (nativeHoferOriginalArcContactAction α (F.projection n) e ε) from hArcMass ε hε,
      ENNReal.toReal_ofReal hAction]
  have hp : p∈nativeRoundBoundary r :=
    (actual_native_bishop_original_Cayley_seam_arc_positive_orientation hr hρ q
     (native_cayley_radial_dir_unit b)).2.1 (mem_univ 0)
  have hzN : ‖z‖=r+a*ρ :=
    (native_hofer_moving_exterior_pole_norm_and_offset hr (mul_pos ha hρ) hp).1
  have hz : r<‖z‖ := by rw [hzN]; linarith [mul_pos ha hρ]
  obtain ⟨hv,hUnit,hEq⟩ := native_hofer_exterior_peak_closed_disk_exact_scaled_harmonic_test hr hz
  have hV : MeasurableSet V := measurableSet_ball
  have hD : MeasurableSet D := (native_hofer_round_disk_isOpen r).measurableSet
  have hSupport : ∀ᵐ x ∂Λ,x∈D := by
    apply ae_iff.mpr
    change ((volume : Measure P).restrict D).withDensity (fun x=>ENNReal.ofReal (H x)) Dᶜ=0
    rw [withDensity_apply _ hD.compl,Measure.restrict_restrict hD.compl,compl_inter_self,
      Measure.restrict_empty,lintegral_zero_measure]
  have hvi (ξ : Measure P) [IsFiniteMeasure ξ] : Integrable v ξ :=
    (integrable_const (1:ℝ)).mono' hv.aestronglyMeasurable
      (Eventually.of_forall (fun x=>by rw [Real.norm_of_nonneg (hUnit x).1]; exact (hUnit x).2))
  have hArcLower : ∀ y∈Γ,c≤v y :=
    native_hofer_moving_exterior_peak_lower_on_actual_original_Cayley_arc
      hr hρ q (native_cayley_radial_dir_unit b) hε ha
  have hLow : c*nativeHoferOriginalArcContactAction α (F.projection n) e ε≤∫ y,v y ∂μ := by
    rw [←hMass]
    exact (setIntegral_ge_of_const_le_real hΓ (measure_ne_top μ Γ) hArcLower (hvi μ).integrableOn).trans
      (setIntegral_le_integral (hvi μ) (Eventually.of_forall (fun y=>(hUnit y).1)))
  let W := nativeHoferExteriorPoleDomain z
  have hW : IsOpen W := native_hofer_exterior_pole_domain_open z
  have hDW : nativeHoferRoundClosedDisk r⊆W := native_hofer_exterior_pole_avoids_closed_disk hr hz
  have hS := native_hofer_exterior_disk_test_smooth z
  have hw : ContDiffOn ℝ ∞ w W := contDiffOn_const.mul hS
  have hLap (x : P) (hx : x∈D) : nativeCylinderLaplacian w x=0 := by
    let g := nativeHoferExteriorDiskTest z
    have hEqw : w=fun x=>nativeHoferExteriorPeakCoefficient r z*g x+(0:ℝ)*g x+0 := by
      funext x
      simp [w,g]
    have hxW := hDW (native_hofer_round_disk_subset_closed r hx)
    rw [hEqw,native_hofer_actual_laplacian_linear g g _ _ _ hW hS hS x hxW,
      native_hofer_exterior_disk_test_true_laplacian_zero z x hxW]
    simp
  have hGreen : (∫ x,v x ∂Λ)=∫ x,v x ∂μ :=
    actual_native_bishop_original_harmonic_test_integrals_equal F hr hα hX hJJ hPos
      n b hρ v w hv hEq hW hDW hw hLap
  have hNear : (∫ x in V,v x ∂Λ)≤Λ.real V := by
    have hI := setIntegral_mono (hvi Λ).integrableOn
      (integrable_const (1:ℝ) (μ:=Λ.restrict V)) (fun x=>(hUnit x).2)
    rwa [setIntegral_const,smul_eq_mul,mul_one] at hI
  have hTail : (∫ x in Vᶜ,v x ∂Λ)≤κ*C := by
    have hI := setIntegral_mono_on_ae (hvi Λ).integrableOn
      (integrable_const κ (μ:=Λ.restrict Vᶜ)) hV.compl
      (hSupport.mono fun x hx hOut=>native_hofer_moving_exterior_peak_tail_on_entire_original_disk
        hr (mul_pos ha hρ) hℓ hp (native_hofer_round_disk_subset_closed r hx)
        (le_of_not_gt hOut))
    have hUniv : Λ.real univ≤C := by
      have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCap
      rwa [ENNReal.toReal_ofReal hC] at h
    have hComp : Λ.real Vᶜ≤Λ.real univ := measureReal_mono (subset_univ _)
    rw [setIntegral_const,smul_eq_mul,mul_comm] at hI
    exact hI.trans (mul_le_mul_of_nonneg_left (hComp.trans hUniv) hκ)
  obtain ⟨hNN,hArea⟩ := actual_native_bishop_original_disk_horizontal_area_measure_subdomain
      F hr hα hX hPos n V hV
  have hIdent : Λ.real V=∫ x in V∩D,H x := by
    rw [measureReal_def,show Λ V=ENNReal.ofReal (∫ x in V∩D,H x) from hArea,
      ENNReal.toReal_ofReal hNN]
  change c*nativeHoferOriginalArcContactAction α (F.projection n) e ε≤
    (∫ x in V∩D,H x)+κ*C
  rw [←hIdent]
  rw [←hGreen,←integral_add_compl hV (hvi Λ)] at hLow
  exact hLow.trans (add_le_add hNear hTail)

#print axioms actual_native_bishop_original_arc_controls_same_scale_horizontal_area
end CannasHarness.Smooth.Ch11HoferNativeBubble

