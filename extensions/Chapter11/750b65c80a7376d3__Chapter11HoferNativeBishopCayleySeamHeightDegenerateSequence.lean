import CannasHarness.Chapter11HoferNativeBishopCayleyOriginalOutwardHeight

/-! Exact asymptotic distinction: a single positive outward slope
gives a positive Cayley slope for that disk, but a uniform positive
Cayley lower bound requires at least inverse-radius growth in the
original slopes. Bounded original slopes instead disappear. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 20500000
set_option synthInstance.maxHeartbeats 1300000
noncomputable section
open Set Metric Filter Function Manifold
open scoped ContDiff Topology Manifold
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble Ch11HoferCharacteristicDisk
local notation "P" => CylinderModel

theorem native_hofer_Cayley_seam_normal_factor_tends_zero_even_moving
    (r : ℝ) (ρ t : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (h0 : Tendsto ρ atTop (𝓝 0)) :
    Tendsto (fun n=>nativeHoferCayleySeamNormalFactor r (ρ n) (t n)) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h0
    (Eventually.of_forall (fun n=>(native_hofer_Cayley_seam_normal_factor_pos_le r (ρ n) (t n) (hρ n)).1.le))
    (Eventually.of_forall (fun n=>(native_hofer_Cayley_seam_normal_factor_pos_le r (ρ n) (t n) (hρ n)).2))

theorem native_hofer_Cayley_seam_normal_factor_ratio_tends_one
    (r : ℝ) (ρ t : ℕ→ℝ) (hρ : ∀ n,0<ρ n)
    (hSmall : Tendsto (fun n=>ρ n*t n) atTop (𝓝 0)) :
    Tendsto (fun n=>nativeHoferCayleySeamNormalFactor r (ρ n) (t n)/ρ n) atTop (𝓝 1) := by
  let D n := 1+(nativeCayleyScale r (ρ n)*t n)^2
  have hProd : Tendsto (fun n=>nativeCayleyScale r (ρ n)*t n) atTop (𝓝 0) := by
    have hh : Tendsto (fun n=>(ρ n*t n)/(2*r)) atTop (𝓝 0) := by
      simpa only [zero_div] using hSmall.div_const (2*r)
    refine hh.congr fun n=>?_
    unfold nativeCayleyScale
    ring
  have hD : Tendsto D atTop (𝓝 1) := by
    change Tendsto (fun n=>1+(nativeCayleyScale r (ρ n)*t n)^2) atTop (𝓝 1)
    simpa only [zero_pow (by decide : (2:ℕ)≠0),add_zero] using
      (tendsto_const_nhds (x:=(1:ℝ))).add (hProd.pow 2)
  have hInv : Tendsto (fun n=>(D n)⁻¹) atTop (𝓝 1) := by
    simpa only [inv_one] using hD.inv₀ one_ne_zero
  refine hInv.congr fun n=>?_
  change (D n)⁻¹=(ρ n/D n)/ρ n
  field_simp [(hρ n).ne',show D n≠0 by dsimp [D]; positivity]

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
variable {α : Form E M 1} {X : SmoothVectorField E M} {J : M→E→L[ℝ]E}
  {r : ℝ} {ι : P→M} {K : Set P}

theorem actual_native_bishop_Cayley_bounded_original_outward_height_dies_in_rescaling
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (h0 : Tendsto ρ atTop (𝓝 0))
    (height : ℝ) (z : ℕ→P) (hz : ∀ n,(z n).1=0)
    (L : ℝ)
    (hBound : ∀ᶠ n in atTop,|nativeHoferOriginalOutwardHeightJet r (F.height n)
      (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) (z n))|≤L) :
    Tendsto (fun n=>fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height n) (z n) domainS)
      atTop (𝓝 0) := by
  let a n := fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height n) (z n) domainS
  let fac n := nativeHoferCayleySeamNormalFactor r (ρ n) (z n).2
  have hfac : Tendsto fac atTop (𝓝 0) :=
    native_hofer_Cayley_seam_normal_factor_tends_zero_even_moving r ρ (fun n=>(z n).2) hρ h0
  have hLim : Tendsto (fun n=>fac n*L) atTop (𝓝 0) := by
    simpa only [zero_mul] using hfac.mul (tendsto_const_nhds (x:=L))
  have hLe : ∀ᶠ n in atTop,‖a n‖≤fac n*L := by
    filter_upwards [hBound] with n hn
    have hA : a n=fac n*nativeHoferOriginalOutwardHeightJet r (F.height n)
        (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) (z n)) :=
      actual_native_bishop_Cayley_seam_original_outward_height_scale F hr b ρ hρ height n (z n) (hz n)
    have hfac₀ : 0≤fac n := (native_hofer_Cayley_seam_normal_factor_pos_le r (ρ n) (z n).2 (hρ n)).1.le
    rw [hA,Real.norm_eq_abs,abs_mul,abs_of_nonneg hfac₀]
    exact mul_le_mul_of_nonneg_left hn hfac₀
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) hLim
    (Eventually.of_forall (fun n=>norm_nonneg (a n))) hLe

theorem actual_native_bishop_Cayley_positive_normal_gap_requires_original_inverse_scale_growth
    (F : NativeFixedCharacteristicBishopFamily α X J r ι K) (hr : 0<r)
    (b : ℕ→P) (ρ : ℕ→ℝ) (hρ : ∀ n,0<ρ n) (h0 : Tendsto ρ atTop (𝓝 0))
    (height : ℝ) (z : ℕ→P) (hz : ∀ n,(z n).1=0) (η : ℝ) (hη : 0<η)
    (hGap : ∀ᶠ n in atTop,η≤fderiv ℝ (nativeHoferBishopCayleyFixedHeight F b ρ height n) (z n) domainS) :
    let D n := nativeHoferOriginalOutwardHeightJet r (F.height n)
      (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) (z n))
    (∀ᶠ n in atTop,η/(ρ n)≤D n) ∧ Tendsto D atTop atTop := by
  let D n := nativeHoferOriginalOutwardHeightJet r (F.height n)
    (nativeCayleyDiskChart r (ρ n) (nativeCayleyRadialDir (b n)) (z n))
  have hInv : ∀ᶠ n in atTop,η/(ρ n)≤D n := by
    filter_upwards [hGap] with n hn
    have hh := ((actual_native_bishop_Cayley_seam_height_sign_and_exact_quantitative_threshold
      F hr b ρ hρ height n (z n) (hz n)).2 η).mp hn
    have hs : 1≤1+(nativeCayleyScale r (ρ n)*(z n).2)^2 := by
      linarith only [sq_nonneg (nativeCayleyScale r (ρ n)*(z n).2)]
    apply (div_le_iff₀ (hρ n)).mpr
    have hn' := (div_le_iff₀ (hρ n)).mp hh
    exact (by simpa only [mul_one] using (mul_le_mul_of_nonneg_left hs hη.le) : η≤η*(1+
      (nativeCayleyScale r (ρ n)*(z n).2)^2)).trans hn'
  refine ⟨hInv,tendsto_atTop.mpr ?_⟩
  intro M
  let M₁ := max 1 M
  have hM : 0<M₁ := zero_lt_one.trans_le (le_max_left _ _)
  have hSmall : ∀ᶠ n in atTop,ρ n<η/M₁ := h0.eventually (Iio_mem_nhds (div_pos hη hM))
  filter_upwards [hInv,hSmall] with n hn hN
  have hb := (lt_div_iff₀ hM).mp hN
  have hB' : M₁<η/(ρ n) := (lt_div_iff₀ (hρ n)).mpr (by simpa only [mul_comm] using hb)
  exact (le_max_right _ _).trans (hB'.le.trans hn)

#print axioms native_hofer_Cayley_seam_normal_factor_tends_zero_even_moving
#print axioms native_hofer_Cayley_seam_normal_factor_ratio_tends_one
#print axioms actual_native_bishop_Cayley_bounded_original_outward_height_dies_in_rescaling
#print axioms actual_native_bishop_Cayley_positive_normal_gap_requires_original_inverse_scale_growth
end CannasHarness.Smooth.Ch11HoferNativeBoundary
