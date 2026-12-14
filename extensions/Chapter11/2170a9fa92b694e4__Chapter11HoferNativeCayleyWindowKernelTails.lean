import CannasHarness.Chapter11HoferNativeCayleyExteriorWindowExact
import CannasHarness.Chapter11HoferNativeMovingExteriorPeakBounds

/-! The actual Cayley window controls both tails: for a fixed scale
parameter its genuine interior harmonic weight vanishes at spatial
infinity, and as the parameter grows the weight converges to one
pointwise on the fixed native domain. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13000000
noncomputable section
open Set Filter Function Metric Topology
open scoped Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeDisk Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "cx" => Complex.equivRealProdCLM.symm

theorem native_hofer_cayley_harmonic_window_continuousOn {R : ℝ} (hR : 0<R) :
    ContinuousOn (nativeHoferCayleyHarmonicWindow R) nativeHoferCROpenLeft := by
  simp only [show nativeHoferCayleyHarmonicWindow R=
      fun z=>R*(R-z.1)/((R-z.1)^2+z.2^2) from funext (native_hofer_cayley_harmonic_window_ratio R)]
  exact (continuous_const.mul (continuous_const.sub continuous_fst)).continuousOn.div
    (((continuous_const.sub continuous_fst).pow 2).add (continuous_snd.pow 2)).continuousOn fun z hz=>
      (add_pos_of_pos_of_nonneg
        (sq_pos_of_pos (sub_pos.mpr ((show z.1<0 from hz).trans hR))) (sq_nonneg _)).ne'

theorem native_hofer_cayley_harmonic_window_decay {R : ℝ} (hR : 0<R)
    (z : P) (hz : z.1≤0) {S : ℝ} (hS : 0<S) (hTail : S≤‖z‖) :
    nativeHoferCayleyHarmonicWindow R z≤R/S := by
  let w := (R:ℂ)-cx z
  have hP : ‖z‖≤‖cx z‖ := by
    simpa only [dist_zero_right,map_zero,sub_zero] using
      (native_hofer_original_product_and_complex_chord_bounds z (0:P)).1
  have hW : ‖cx z‖≤‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←Complex.normSq_eq_norm_sq,←Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.normSq_apply]
    change z.1*z.1+z.2*z.2≤(R-z.1)*(R-z.1)+(0-z.2)*(0-z.2)
    nlinarith only [mul_nonneg hR.le (neg_nonneg.mpr hz),sq_nonneg R]
  calc
    _≤‖(R:ℂ)/w‖ := Complex.re_le_norm _
    _=R/‖w‖ := by rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
    _≤R/S := div_le_div_of_nonneg_left hR.le hS ((hTail.trans hP).trans hW)

theorem native_hofer_cayley_harmonic_window_tendsto_one (z : P) (hz : z.1≤0) :
    Tendsto (fun R : ℝ=>nativeHoferCayleyHarmonicWindow R z) atTop (𝓝 1) := by
  have hInv : Tendsto (fun R : ℝ=>R⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h₁ : Tendsto (fun R : ℝ=>1-z.1*R⁻¹) atTop (𝓝 1) := by
    simpa only [mul_zero,sub_zero] using (tendsto_const_nhds (x:=(1:ℝ))).sub
      ((tendsto_const_nhds (x:=z.1)).mul hInv)
  have h₂ : Tendsto (fun R : ℝ=>z.2*R⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x:=z.2)).mul hInv
  have hD : Tendsto (fun R : ℝ=>(1-z.1*R⁻¹)^2+(z.2*R⁻¹)^2) atTop (𝓝 1) := by
    simpa only [one_pow,zero_pow (show (2:ℕ)≠0 by decide),add_zero] using (h₁.pow 2).add (h₂.pow 2)
  have hT : Tendsto (fun R : ℝ=>(1-z.1*R⁻¹)/((1-z.1*R⁻¹)^2+(z.2*R⁻¹)^2)) atTop (𝓝 1) := by
    change Tendsto ((fun R : ℝ=>1-z.1*R⁻¹) / (fun R : ℝ=>(1-z.1*R⁻¹)^2+(z.2*R⁻¹)^2))
      atTop (𝓝 1)
    simpa only [div_one] using h₁.div hD one_ne_zero
  refine hT.congr' ?_
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [native_hofer_cayley_harmonic_window_ratio]
  have hN : 0<R-z.1 := by linarith
  have hD₀ : 0<(R-z.1)^2+z.2^2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hN) (sq_nonneg _)
  have hD₁ : 0<(1-z.1*R⁻¹)^2+(z.2*R⁻¹)^2 := by
    apply add_pos_of_pos_of_nonneg _ (sq_nonneg _)
    apply sq_pos_of_pos
    linarith only [mul_nonpos_of_nonpos_of_nonneg hz (inv_nonneg.mpr hR.le)]
  field_simp [hR.ne',hD₀.ne',hD₁.ne']

#print axioms native_hofer_cayley_harmonic_window_continuousOn
#print axioms native_hofer_cayley_harmonic_window_decay
#print axioms native_hofer_cayley_harmonic_window_tendsto_one
end CannasHarness.Smooth.Ch11HoferNativeBoundary
