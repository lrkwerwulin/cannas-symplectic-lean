import CannasHarness.Chapter11HoferNativeCayleyWeightCompactTail

/-! Real boundary action at the actual moving Cayley scale converges
for each fixed positive window parameter. Sending the window
parameter to infinity afterwards captures exactly the actual open
left horizontal area, not the entirety of the original weak atom. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20000000
set_option synthInstance.maxHeartbeats 1450000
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

theorem native_hofer_cayley_scale_window_eventually_valid {r : ℝ}
    {ρ : ℕ→ℝ} (hρ : Tendsto ρ atTop (𝓝 0)) (R : ℝ) :
    ∀ᶠ n in atTop,nativeCayleyScale r (ρ n)*R<1 := by
  have hL : Tendsto (fun n=>nativeCayleyScale r (ρ n)*R) atTop (𝓝 0) := by
    simpa only [nativeCayleyScale,zero_div,zero_mul] using
      (hρ.div_const (2*r)).mul (tendsto_const_nhds (x:=R))
  exact hL.eventually (Iio_mem_nhds zero_lt_one)

theorem actual_native_bishop_moving_Cayley_boundary_action_limits
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (hα : α.IsSmooth) (hX : IsReebVectorField α X)
    (hJJ : ∀ p w,Form.eval₁ α p w=0→J p (J p w)=-w)
    (hPos : ∀ p w,Form.eval₁ α p w=0→0≤Form.eval₂ (Form.exteriorDerivative α) p w (J p w))
    {O : Set P} (hO : IsOpen O) (hι : ContMDiffOn IP IE ∞ ι O)
    (hK : IsCompact K) (hKO : K⊆O)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (hScale : Tendsto ρ atTop (𝓝 0)) (A : ℝ)
    {B : ℝ}
    (hCap : ∀ n x,x∈nativeHoferRoundDisk r→
      |nativeHoferBishopOriginalHorizontal F n x|≤B/(ρ n)^2)
    (g : P→ℝ)
    (hg : ContinuousOn g nativeHoferCROpenLeft)
    (hgN : ∀ z∈nativeHoferCROpenLeft,0≤g z)
    (hArea : (∫⁻ z in nativeHoferCROpenLeft,ENNReal.ofReal (g z) ∂volume)≤
      ENNReal.ofReal (nativeFixedCharacteristicContactArea α ι K))
    (hPoint : ∀ z∈nativeHoferCROpenLeft,
      Tendsto (fun n=>nativeHoferBishopSameCayleyUnitDensity F b ρ A n z) atTop (𝓝 (g z))) :
    let q := fun n=>nativeCayleyRadialDir (b n)
    let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection n) (nativeHoferOriginalCayleySeamArc r (ρ n) (q n))
    let f := fun R n=>nativeHoferOriginalCayleyHarmonicWindow r (ρ n) (q n) R
    let m := fun R=>∫ z in nativeHoferCROpenLeft,nativeHoferCayleyHarmonicWindow R z*g z
    let E₀ := ∫⁻ z in nativeHoferCROpenLeft,ENNReal.ofReal (g z) ∂volume
    (∀ R>0,Tendsto (fun n=>∫ x,f R n x ∂(μ n)) atTop (𝓝 (m R))) ∧
      Tendsto m atTop (𝓝 E₀.toReal) := by
  let U := nativeHoferCROpenLeft
  let q := fun n=>nativeCayleyRadialDir (b n)
  let d := nativeHoferBishopSameCayleyUnitDensity F b ρ A
  let μ := fun n=>nativeHoferOriginalCircleContactMeasure α (F.projection n) (nativeHoferOriginalCayleySeamArc r (ρ n) (q n))
  let f := fun R n=>nativeHoferOriginalCayleyHarmonicWindow r (ρ n) (q n) R
  let C := nativeFixedCharacteristicContactArea α ι K
  have hNative (n : ℕ) := actual_native_bishop_Cayley_whole_horizontal_row_data F hr hα hX hPos b ρ hρ A n
  have hOriginal (n : ℕ) := actual_native_bishop_original_disk_horizontal_area_measure_whole_cap
    F hr hα hX hPos hO hι hK hKO n
  have hC : 0≤C := (hOriginal 0).1
  have hMass (n : ℕ) : (∫⁻ z in U,ENNReal.ofReal (d n z) ∂volume)≤ENNReal.ofReal C :=
    (hNative n).2.2.le.trans (hOriginal n).2.2.2
  have hNNat (n : ℕ) (z : P) (hz : z∈U) : 0≤d n z := (hNative n).2.1 z hz
  have hCap' (n : ℕ) (z : P) (hz : z∈U) : d n z≤B := by
    have hzL : z.1<0 := hz
    let T := nativeCayleyDiskChart r (ρ n) (q n)
    let J₀ := nativeCayleyChartJacobian r (ρ n) (q n) z
    have hq : ‖q n‖=1 := native_cayley_radial_dir_unit _
    have hD : T z∈nativeHoferRoundDisk r := (native_cayley_cartesian_bijective_open hr (hρ n) (q n) hq).mapsTo hzL
    have hCap₀ := hCap n (T z) hD
    have hNon : 0≤B/(ρ n)^2 := (abs_nonneg _).trans hCap₀
    obtain ⟨hJ₀,hJ₁⟩ := native_hofer_cayley_actual_jacobian_le_original_scale_squared hr (hρ n) hq z hzL.le
    rw [show d n z=J₀*nativeHoferBishopOriginalHorizontal F n (T z) from
      actual_native_bishop_Cayley_horizontal_density_jacobian F hr hα hX b ρ hρ A n z hzL]
    calc
      _≤J₀*(B/(ρ n)^2) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hCap₀) hJ₀.le
      _≤(ρ n)^2*(B/(ρ n)^2) := mul_le_mul_of_nonneg_right hJ₁ hNon
      _=B := by field_simp [(hρ n).ne']
  refine ⟨?_,?_⟩
  · intro R hR
    have hCvg := native_hofer_cayley_actual_weighted_mass_fixed_window_tendsto d g
      (fun n=>(hNative n).1) hg hNNat hgN hC hCap' hMass hArea hPoint hR
    refine hCvg.congr' ?_
    filter_upwards [native_hofer_cayley_scale_window_eventually_valid (r:=r) hScale R] with n hn
    have hB := actual_native_bishop_moving_harmonic_boundary_window_exact_pairing
      F hr hα hX hJJ hPos b ρ hρ A n hR hn
    change (∫ z in U,nativeHoferCayleyHarmonicWindow R z*d n z)=∫ x,f R n x ∂(μ n)
    rw [hB]
    apply integral_eq_lintegral_of_nonneg_ae
    · refine (ae_restrict_mem native_hofer_CR_open_left_isOpen.measurableSet).mono fun z hz=>?_
      exact mul_nonneg (native_hofer_cayley_harmonic_window_bounds hR z (show z.1<0 from hz).le).1 (hNNat n z hz)
    · exact ((native_hofer_cayley_harmonic_window_continuousOn hR).mul (hNative n).1).aestronglyMeasurable
        native_hofer_CR_open_left_isOpen.measurableSet
  · have he : (∫ z in U,g z)=(∫⁻ z in U,ENNReal.ofReal (g z) ∂volume).toReal :=
      integral_eq_lintegral_of_nonneg_ae ((ae_restrict_mem native_hofer_CR_open_left_isOpen.measurableSet).mono hgN)
        (hg.aestronglyMeasurable native_hofer_CR_open_left_isOpen.measurableSet)
    rw [←he]
    exact native_hofer_cayley_actual_weighted_mass_window_exhausts g hg hgN hC hArea

#print axioms native_hofer_cayley_scale_window_eventually_valid
#print axioms actual_native_bishop_moving_Cayley_boundary_action_limits
end CannasHarness.Smooth.Ch11HoferNativeBubble
