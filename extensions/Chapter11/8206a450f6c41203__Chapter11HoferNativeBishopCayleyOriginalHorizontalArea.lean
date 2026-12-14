import CannasHarness.Chapter11HoferNativeCayleyTrueNearDepth

/-! Exact change of variables for the literal horizontal dα area
of the same smooth Bishop map. The cutoff is the constant one
through the entire circle-to-disk transport, not a supremum or a
strict logistic cutoff. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 23500000
set_option synthInstance.maxHeartbeats 1550000
noncomputable section
open Set Filter Function Manifold MeasureTheory
open scoped ContDiff Manifold Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel
local notation "IP" => 𝓘(ℝ,P)
local notation "rad" => nativeHoferEuclideanRadius
variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
local notation "IE" => 𝓘(ℝ,E)
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

def nativeHoferBishopOriginalHorizontal (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (n : ℕ) : P→ℝ :=
  nativeHalfHorizontalDensity α X (fun p v=>J p v) (F.projection n)

def nativeHoferBishopSameCayleyUnitDensity (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (b : ℕ→P) (ρ : ℕ→ℝ) (height : ℝ) (n : ℕ) : P→ℝ :=
  actualHoferDensity α (nativeHoferBishopCayleyProjection F b ρ n)
    (nativeHoferBishopCayleyFixedHeight F b ρ height n) unitHoferCutoff.toFun

theorem actual_native_bishop_Cayley_horizontal_density_jacobian
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (height : ℝ) (n : ℕ) (z : P) (hz : z.1<0) :
    let q := nativeCayleyRadialDir (b n)
    let T := nativeCayleyDiskChart r (ρ n) q
    nativeHoferBishopSameCayleyUnitDensity F b ρ height n z=
      nativeCayleyChartJacobian r (ρ n) q z*(nativeHoferBishopOriginalHorizontal F n (T z)) := by
  let q := nativeCayleyRadialDir (b n)
  let T := nativeCayleyDiskChart r (ρ n) q
  let shift := F.boundaryHeight n-height
  have hq : ‖q‖=1 := native_cayley_radial_dir_unit (b n)
  have hD : nativeHoferRoundDisk r⊆F.neighborhood n :=
    (native_hofer_round_disk_subset_closed r).trans (F.roundClosed_subset n)
  have ht := (native_cayley_cartesian_bijective_open hr (hρ n) q hq).mapsTo hz
  have h := native_cayley_cutoff_density_transport α hα (F.projection n) (F.height n)
    (F.isOpen_neighborhood n) (F.projection_smooth n) (F.height_smooth n)
    hr (hρ n) hq hD shift unitHoferCutoff z hz
  change nativeHoferBishopSameCayleyUnitDensity F b ρ height n z=
    nativeCayleyChartJacobian r (ρ n) q z*
      actualHoferDensity α (F.projection n) (F.height n) unitHoferCutoff.toFun (T z) at h
  exact h.trans (congrArg (fun a : ℝ=>nativeCayleyChartJacobian r (ρ n) q z*a)
    (actual_native_bishop_original_disk_horizontal_eq_unit_density F hα hX n (T z) ht).symm)

theorem actual_native_bishop_Cayley_horizontal_area_exact_image
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (height : ℝ) (n : ℕ) {S : Set P} (hS : MeasurableSet S) (hL : S⊆{z : P|z.1<0}) :
    let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
    let H := nativeHoferBishopOriginalHorizontal F n
    MeasurableSet (T '' S) ∧ IntegrableOn H (T '' S) volume ∧
      (∫⁻ z in S,ENNReal.ofReal (nativeHoferBishopSameCayleyUnitDensity F b ρ height n z) ∂volume)=
        ENNReal.ofReal (∫ y in T '' S,H y ∂volume) := by
  let q := nativeCayleyRadialDir (b n)
  let T := nativeCayleyDiskChart r (ρ n) q
  let H := nativeHoferBishopOriginalHorizontal F n
  let D := nativeHoferRoundDisk r
  have hq : ‖q‖=1 := native_cayley_radial_dir_unit (b n)
  have hBij := native_cayley_cartesian_bijective_open hr (hρ n) q hq
  have hImg : T '' S⊆D := by
    rintro _ ⟨z,hz,rfl⟩
    exact hBij.mapsTo (hL hz)
  have hm : MeasurableSet (T '' S) :=
    measurable_image_of_fderivWithin hS
      (fun z hz=>(native_cayley_left_hasFDerivAt hr (hρ n) q z (show z.1<0 from hL hz).le).hasFDerivWithinAt)
      (hBij.injOn.mono hL)
  obtain ⟨hi,hPos⟩ := actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hJ n
  have hInt : IntegrableOn H (T '' S) volume := hi.mono_set hImg
  have h0 : 0≤ᵐ[(volume:Measure P).restrict (T '' S)] H := (ae_restrict_iff' hm).mpr
    (Eventually.of_forall (fun y hy=>hPos y (hImg hy)))
  refine ⟨hm,hInt,?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hInt h0]
  have hEq := native_cayley_chart_lintegral_image hr (hρ n) hq hS hL (fun y=>ENNReal.ofReal (H y))
  refine (setLIntegral_congr_fun hS (fun z hz=>?_)).trans hEq
  rw [actual_native_bishop_Cayley_horizontal_density_jacobian F hr hα hX b ρ hρ height n z (hL hz)]
  exact ENNReal.ofReal_mul (native_cayley_chart_actual_jacobian hr (hρ n) hq z (show z.1<0 from hL hz).le).2.le

theorem actual_native_bishop_Cayley_patch_mass_lower_in_original_near_depth_block
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJ : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (height : ℝ) (n : ℕ) {δ R₀ cap : ℝ} (hδ : 0<δ)
    (hsmall : ρ n*R₀≤2*r) {z₀ : P} (hz₀ : z₀.1=0)
    {S : Set P} (hS : MeasurableSet S) (hDeep : ∀ z∈S,δ≤ -z.1)
    (hR : ∀ z∈S,rad z≤R₀) (hNear : ∀ z∈S,rad (z-z₀)≤cap) :
    let T := nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
    let H := nativeHoferBishopOriginalHorizontal F n
    let B := nativeHoferRoundSeamConcentrationBlock r (ρ n) (δ/4) cap (T z₀)
    ∀ ε : ℝ,ENNReal.ofReal ε≤(∫⁻ z in S,
        ENNReal.ofReal (nativeHoferBishopSameCayleyUnitDensity F b ρ height n z) ∂volume) →
      ε≤(∫ y in B,H y ∂volume) := by
  let q := nativeCayleyRadialDir (b n)
  let T := nativeCayleyDiskChart r (ρ n) q
  let H := nativeHoferBishopOriginalHorizontal F n
  let B := nativeHoferRoundSeamConcentrationBlock r (ρ n) (δ/4) cap (T z₀)
  have hq : ‖q‖=1 := native_cayley_radial_dir_unit (b n)
  have hL : S⊆{z : P|z.1<0} := fun z hz=>show z.1<0 by linarith only [hDeep z hz,hδ]
  have hIn : T '' S⊆B := native_hofer_Cayley_patch_maps_into_exact_original_near_depth_block hr
    (hρ n) hδ hsmall q hq hz₀ hDeep hR hNear
  have hB : B⊆nativeHoferRoundDisk r := inter_subset_left
  have hm : MeasurableSet B := native_hofer_round_seam_concentration_block_measurable _ _ _ _ _
  obtain ⟨hi,hPos⟩ := actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hJ n
  have hI : IntegrableOn H B volume := hi.mono_set hB
  have h₀ : 0≤ᵐ[(volume:Measure P).restrict B] H := (ae_restrict_iff' hm).mpr
    (Eventually.of_forall (fun y hy=>hPos y (hB hy)))
  have hNN : 0≤∫ y in B,H y ∂volume := integral_nonneg_of_ae h₀
  have hExact := (actual_native_bishop_Cayley_horizontal_area_exact_image F hr hα hX hJ
    b ρ hρ height n hS hL).2.2
  change ∀ ε : ℝ,ENNReal.ofReal ε≤(∫⁻ z in S,
    ENNReal.ofReal (nativeHoferBishopSameCayleyUnitDensity F b ρ height n z) ∂volume) →
    ε≤(∫ y in B,H y ∂volume)
  intro ε hε
  apply (ENNReal.ofReal_le_ofReal_iff hNN).mp
  calc
    _≤∫⁻ z in S,ENNReal.ofReal (nativeHoferBishopSameCayleyUnitDensity F b ρ height n z) ∂volume := hε
    _=ENNReal.ofReal (∫ y in T '' S,H y ∂volume) := hExact
    _≤_ := ENNReal.ofReal_le_ofReal (setIntegral_mono_set hI h₀ (Eventually.of_forall hIn))

#print axioms actual_native_bishop_Cayley_horizontal_density_jacobian
#print axioms actual_native_bishop_Cayley_horizontal_area_exact_image
#print axioms actual_native_bishop_Cayley_patch_mass_lower_in_original_near_depth_block
end CannasHarness.Smooth.Ch11HoferNativeBoundary
