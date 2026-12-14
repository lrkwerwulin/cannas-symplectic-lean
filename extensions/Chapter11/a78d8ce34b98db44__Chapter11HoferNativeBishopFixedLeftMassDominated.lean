import CannasHarness.Chapter11HoferNativeCayleyInwardFixedInverseWindow
import CannasHarness.Chapter11HoferNativeBishopCayleyOriginalHorizontalArea

/-! True Jacobian transfer and dominated convergence on the fixed
strict-left window which contains the actual original near-deep mass
in its image. The integrands are the actual same-row Cayley unit
densities, not independently chosen representatives. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 26000000
set_option synthInstance.maxHeartbeats 1400000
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

theorem actual_native_bishop_Cayley_fixed_left_unit_mass_tends_by_original_density_cap
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (hr : 0<r) (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (A : ℝ)
    {B : ℝ} (hB : 0≤B)
    (hCap : ∀ n x,x∈nativeHoferRoundDisk r→
      |nativeHoferBishopOriginalHorizontal F n x|≤B/(ρ n)^2)
    {W : Set P} (hW : IsCompact W) (hL : W⊆nativeHoferCROpenLeft)
    (g : P→ℝ) (hLim : ∀ z∈W,
      Tendsto (fun n=>nativeHoferBishopSameCayleyUnitDensity F b ρ A n z) atTop (𝓝 (g z))) :
    Tendsto (fun n=>∫⁻ z in W,ENNReal.ofReal (nativeHoferBishopSameCayleyUnitDensity F b ρ A n z) ∂volume)
      atTop (𝓝 (∫⁻ z in W,ENNReal.ofReal (g z) ∂volume)) := by
  let U := nativeHoferCROpenLeft
  let hU := native_hofer_CR_open_left_isOpen
  let μ := (volume : Measure P).restrict W
  let H := nativeHoferBishopOriginalHorizontal F
  let d := nativeHoferBishopSameCayleyUnitDensity F b ρ A
  have hWM : MeasurableSet W := hW.isClosed.measurableSet
  have hCapD (n : ℕ) (z : P) (hz : z∈W) : d n z≤B := by
    let q := nativeCayleyRadialDir (b n)
    let T := nativeCayleyDiskChart r (ρ n) q
    let D := nativeCayleyChartJacobian r (ρ n) q z
    have hq : ‖q‖=1 := native_cayley_radial_dir_unit (b n)
    have hzL : z.1<0 := hL hz
    have hx : T z∈nativeHoferRoundDisk r :=
      (native_cayley_cartesian_bijective_open hr (hρ n) q hq).mapsTo hzL
    obtain ⟨hD₀,hD⟩ := native_hofer_cayley_actual_jacobian_le_original_scale_squared hr (hρ n) hq z hzL.le
    have hE : d n z=D*H n (T z) :=
      actual_native_bishop_Cayley_horizontal_density_jacobian F hr hα hX b ρ hρ A n z hzL
    have hN : H n (T z)≤B/(ρ n)^2 := (le_abs_self _).trans (hCap n (T z) hx)
    rw [hE]
    calc
      _≤D*(B/(ρ n)^2) := mul_le_mul_of_nonneg_left hN hD₀.le
      _≤(ρ n)^2*(B/(ρ n)^2) := mul_le_mul_of_nonneg_right hD (by positivity)
      _=B := by field_simp [(hρ n).ne']
  have hCont (n : ℕ) : ContinuousOn (d n) U := by
    let u := nativeHoferBishopCayleyProjection F b ρ n
    let a := nativeHoferBishopCayleyFixedHeight F b ρ A n
    have hSub : U⊆{z : P|z.1≤0} := fun z hz=>(show z.1<0 from hz).le
    obtain ⟨hu,ha⟩ := actual_native_bishop_Cayley_smooth_fixed_height_closed_left F hr b ρ A hρ n
    intro z hz
    exact (actual_hofer_density_continuousAt α hα u hU (hu.mono hSub) a unitHoferCutoff.toFun z hz
      ((ha.mono hSub z hz).contDiffAt (hU.mem_nhds hz)) unitHoferCutoff.smooth.contDiffAt).continuousWithinAt
  have haE (n : ℕ) : AEMeasurable (fun z=>ENNReal.ofReal (d n z)) μ :=
    ((ENNReal.continuous_ofReal.comp_continuousOn (hCont n)).mono hL).aemeasurable hWM
  have hMem : ∀ᵐ z ∂μ,z∈W := ae_restrict_mem hWM
  have hMinor (n : ℕ) : (fun z=>ENNReal.ofReal (d n z))≤ᵐ[μ](fun _=>ENNReal.ofReal B) :=
    hMem.mono (fun z hz=>ENNReal.ofReal_le_ofReal (hCapD n z hz))
  have hFin : (∫⁻ _ : P in W,ENNReal.ofReal B ∂volume)≠⊤ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hW.measure_ne_top
  exact tendsto_lintegral_of_dominated_convergence' (fun _=>ENNReal.ofReal B) haE hMinor hFin
    (hMem.mono (fun z hz=>ENNReal.tendsto_ofReal (hLim z hz)))

theorem actual_native_bishop_original_inward_mass_transfers_to_fixed_left_limit
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K)
    (hr : 0<r) (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hPos : ∀ p v,Form.eval₁ α p v=0→0≤Form.eval₂ (Form.exteriorDerivative α) p v (J p v))
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (hρ₀ : Tendsto ρ atTop (𝓝 0)) (A : ℝ)
    {B : ℝ} (hB : 0≤B)
    (hCap : ∀ n x,x∈nativeHoferRoundDisk r→
      |nativeHoferBishopOriginalHorizontal F n x|≤B/(ρ n)^2)
    {w δ q : ℝ} (hw : 0≤w) (hδ : 0<δ)
    (g : P→ℝ) (hLim : ∀ z∈nativeHoferCROpenLeft,
      Tendsto (fun n=>nativeHoferBishopSameCayleyUnitDensity F b ρ A n z) atTop (𝓝 (g z)))
    (hMass : ∀ᶠ n in atTop,q<∫ x in
      (ball (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) 0) (w*ρ n)∩
        nativeHoferRoundDisk r)∩{y | δ*ρ n≤nativeHoferOriginalInwardDepth r y},
      nativeHoferBishopOriginalHorizontal F n x) :
    let W := nativeHoferCayleyInwardFixedWindow w δ
    Tendsto (fun n=>∫⁻ z in W,ENNReal.ofReal (nativeHoferBishopSameCayleyUnitDensity F b ρ A n z) ∂volume)
      atTop (𝓝 (∫⁻ z in W,ENNReal.ofReal (g z) ∂volume)) ∧
      ENNReal.ofReal q≤∫⁻ z in W,ENNReal.ofReal (g z) ∂volume := by
  let W := nativeHoferCayleyInwardFixedWindow w δ
  let T := fun n=>nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n))
  let H := nativeHoferBishopOriginalHorizontal F
  let d := nativeHoferBishopSameCayleyUnitDensity F b ρ A
  let m := fun n=>∫⁻ z in W,ENNReal.ofReal (d n z) ∂volume
  obtain ⟨hW,hL⟩ := native_hofer_cayley_inward_fixed_window_compact_left (w:=w) hδ
  have hWM : MeasurableSet W := hW.isClosed.measurableSet
  have hM : Tendsto m atTop (𝓝 (∫⁻ z in W,ENNReal.ofReal (g z) ∂volume)) :=
    actual_native_bishop_Cayley_fixed_left_unit_mass_tends_by_original_density_cap
      F hr hα hX b ρ hρ A hB hCap hW hL g (fun z hz=>hLim z (hL hz))
  refine ⟨hM,le_of_tendsto_of_tendsto (tendsto_const_nhds (x:=ENNReal.ofReal q)) hM ?_⟩
  have hSmall : Tendsto (fun n=>w*ρ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=w)).mul hρ₀
  filter_upwards [hMass,hSmall.eventually (Iio_mem_nhds (by positivity : 0<r/4))] with n hn hp
  let V := (ball (T n 0) (w*ρ n)∩nativeHoferRoundDisk r)∩
    {y | δ*ρ n≤nativeHoferOriginalInwardDepth r y}
  have hV : V⊆T n '' W :=
    native_hofer_cayley_inward_original_window_subset_fixed_image hr (hρ n) hw
      (show w*ρ n<r/4 from hp).le (nativeCayleyRadialDir (b n)) (native_cayley_radial_dir_unit _)
  obtain ⟨hMeas,hI,hE⟩ :=
    actual_native_bishop_Cayley_horizontal_area_exact_image F hr hα hX hPos b ρ hρ A n hWM hL
  have hImg : T n '' W⊆nativeHoferRoundDisk r := by
    rintro _ ⟨z,hz,rfl⟩
    exact (native_cayley_cartesian_bijective_open hr (hρ n) _ (native_cayley_radial_dir_unit (b n))).mapsTo (hL hz)
  have hh := (actual_native_bishop_original_disk_horizontal_integrable_nonnegative F hr hα hX hPos n).2
  have hP : 0≤ᵐ[(volume : Measure P).restrict (T n '' W)] H n :=
    (ae_restrict_iff' hMeas).mpr (Eventually.of_forall (fun x hx=>hh x (hImg hx)))
  have hn' : q<∫ x in V,H n x := hn
  exact (ENNReal.ofReal_le_ofReal (hn'.le.trans
    (setIntegral_mono_set hI hP (Eventually.of_forall hV)))).trans_eq hE.symm

#print axioms actual_native_bishop_Cayley_fixed_left_unit_mass_tends_by_original_density_cap
#print axioms actual_native_bishop_original_inward_mass_transfers_to_fixed_left_limit
end CannasHarness.Smooth.Ch11HoferNativeBubble

