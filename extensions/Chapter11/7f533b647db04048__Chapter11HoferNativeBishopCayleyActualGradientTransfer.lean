import CannasHarness.Chapter11HoferNativeBishopCayleyOriginalFixedHeight
import CannasHarness.Chapter11HoferNativeCRTwoActualOverlappingLimits

/-! The true Cayley derivative has operator norm at most twice the real
scaling factor everywhere on the closed input half-plane. A uniform
bound on the genuinely scale-normalized original chart derivatives
therefore survives Cayley coordinates and true first-order reflection.
The bound on the original gradients is not claimed from disk energy,
nor imported from the divergent-distance interior selection. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 13500000
noncomputable section
open Set Metric Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy Ch11HoferNativeBubble
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "L" => P→L[ℝ]W
local notation "CE" => Complex.equivRealProdCLM

theorem native_hofer_Cayley_multiplier_norm_le (c : ℂ) :
    ‖nativeCayleyProdMultiplier c‖≤2*‖c‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro z
  have hProd (w : ℂ) : ‖CE w‖≤‖w‖ := by
    change ‖(w.re,w.im)‖≤‖w‖
    rw [Prod.norm_mk]
    exact max_le (Complex.abs_re_le_norm w) (Complex.abs_im_le_norm w)
  have hZ : ‖Complex.equivRealProdCLM.symm z‖≤2*‖z‖ := by
    calc
      ‖Complex.equivRealProdCLM.symm z‖≤|(Complex.equivRealProdCLM.symm z).re|+|(Complex.equivRealProdCLM.symm z).im| := Complex.norm_le_abs_re_add_abs_im _
      _=‖z.1‖+‖z.2‖ := by simp [Complex.equivRealProdCLM_symm_apply,Real.norm_eq_abs]
      _≤2*‖z‖ := by linarith [norm_fst_le z,norm_snd_le z]
  rw [native_cayley_prod_multiplier_apply]
  calc
    ‖CE (Complex.equivRealProdCLM.symm z*c)‖≤‖Complex.equivRealProdCLM.symm z*c‖ := hProd _
    _=‖Complex.equivRealProdCLM.symm z‖*‖c‖ := norm_mul _ _
    _≤(2*‖z‖)*‖c‖ := mul_le_mul_of_nonneg_right hZ (norm_nonneg _)
    _=(2*‖c‖)*‖z‖ := by ring

theorem actual_native_hofer_Cayley_world_derivative_norm_le_scale
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (hq : ‖q‖=1) (z : P) (hz : z.1≤0) :
    ‖fderiv ℝ (nativeCayleyDiskChart r ρ q) z‖≤2*ρ := by
  let c := nativeCayleyScale r ρ
  let w := Complex.equivRealProdCLM.symm z
  have hd : 1≤‖nativeCayleyDenom c w‖ :=
    (native_cayley_denominator_re (native_cayley_scale_pos hr hρ).le hz).trans (Complex.re_le_norm _)
  have hd₂ : 1≤‖nativeCayleyDenom c w‖^2 := by nlinarith
  have hWorld : ‖nativeCayleyWorldDeriv r ρ q w‖≤ρ := by
    rw [nativeCayleyWorldDeriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hρ,
      nativeCayleyRescaledDeriv,norm_div,norm_pow,hq]
    exact mul_le_of_le_one_right hρ.le ((div_le_one (by positivity)).mpr hd₂)
  rw [(native_cayley_left_hasFDerivAt hr hρ q z hz).fderiv]
  exact (native_hofer_Cayley_multiplier_norm_le _).trans (mul_le_mul_of_nonneg_left hWorld (by norm_num))

theorem actual_native_hofer_Cayley_pullback_true_gradient_cap
    {r ρ : ℝ} (hr : 0<r) (hρ : 0<ρ) (q : ℂ) (hq : ‖q‖=1)
    (w : P→W) (z : P) (hz : z.1≤0) (B : NNReal)
    (hw : DifferentiableAt ℝ w (nativeCayleyDiskChart r ρ q z))
    (hOriginal : ρ*‖fderiv ℝ w (nativeCayleyDiskChart r ρ q z)‖≤(B:ℝ)) :
    DifferentiableAt ℝ (w∘nativeCayleyDiskChart r ρ q) z ∧
      ‖fderiv ℝ (w∘nativeCayleyDiskChart r ρ q) z‖≤2*(B:ℝ) := by
  let T := nativeCayleyDiskChart r ρ q
  have hT : DifferentiableAt ℝ T z := (native_cayley_left_hasFDerivAt hr hρ q z hz).differentiableAt
  have hD := hw.hasFDerivAt.comp z hT.hasFDerivAt
  refine ⟨hD.differentiableAt,?_⟩
  rw [hD.fderiv]
  calc
    ‖(fderiv ℝ w (T z)).comp (fderiv ℝ T z)‖≤‖fderiv ℝ w (T z)‖*‖fderiv ℝ T z‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _≤‖fderiv ℝ w (T z)‖*(2*ρ) :=
      mul_le_mul_of_nonneg_left (actual_native_hofer_Cayley_world_derivative_norm_le_scale hr hρ q hq z hz)
        (norm_nonneg _)
    _=2*(ρ*‖fderiv ℝ w (T z)‖) := by ring
    _≤2*(B:ℝ) := mul_le_mul_of_nonneg_left hOriginal (by norm_num)

theorem native_hofer_CR_source_mirror_in_fixed_open_window
    (p : P) (hp : p.1=0) (γ : ℝ) :
    MapsTo nativeHoferSourceMirror (ball p γ) (ball p γ) := by
  intro z hz
  rw [mem_ball,dist_eq_norm] at hz ⊢
  rw [native_hofer_source_mirror_apply]
  change ‖(-z.1-p.1,z.2-p.2)‖<γ
  change ‖(z.1-p.1,z.2-p.2)‖<γ at hz
  simpa only [hp,sub_zero,Prod.norm_mk,norm_neg] using hz

theorem actual_native_hofer_Cayley_gradient_cap_survives_true_reflection
    (v : P→W) {U : Set P} (hU : IsOpen U) (hMir : MapsTo nativeHoferSourceMirror U U)
    (hf : ContDiffOn ℝ 1 (nativeHoferEvenOddExtension v) U) (B : ℝ)
    (hv : ∀ z∈U∩nativeHoferCRClosedLeft,DifferentiableAt ℝ v z ∧ ‖fderiv ℝ v z‖≤B) :
    ∀ z∈U,‖fderiv ℝ (nativeHoferEvenOddExtension v) z‖≤B := by
  let f := nativeHoferEvenOddExtension v
  let K : W→L[ℝ]W := nativeHoferTargetConjugation
  let S := U∩nativeHoferCRClosedLeft
  have hK : ‖K‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro x
    rw [show ‖K x‖=‖x‖ from native_hofer_target_conjugation_norm_apply x,one_mul])
  have hM : ‖nativeHoferSourceMirror‖≤1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one (by
    intro z
    rw [native_hofer_source_mirror_apply,Prod.norm_mk,Prod.norm_mk,norm_neg,one_mul])
  have hUniq : UniqueDiffOn ℝ S := by
    change UniqueDiffOn ℝ (U∩nativeHoferCRClosedLeft)
    rw [inter_comm]
    exact native_hofer_CR_closed_left_uniqueDiffOn.inter hU
  intro z hz
  by_cases ht : z.1≤0
  · have hzS : z∈S := ⟨hz,ht⟩
    have hD : HasFDerivAt f (fderiv ℝ f z) z :=
      (((hf z hz).contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
    have hF : HasFDerivWithinAt v (fderiv ℝ f z) S z :=
      hD.hasFDerivWithinAt.congr' (fun _ hw=> (native_hofer_even_odd_left _ hw.2).symm) hzS
    have he := (hUniq z hzS).eq hF (hv z hzS).1.hasFDerivAt.hasFDerivWithinAt
    exact he.symm ▸ (hv z hzS).2
  · let y := nativeHoferSourceMirror z
    have hn : 0<z.1 := lt_of_not_ge ht
    have hy : y∈S := ⟨hMir hz,neg_nonpos.mpr hn.le⟩
    have hzRight : ∀ᶠ w in 𝓝 z,w∈nativeHoferCROpenRight := native_hofer_CR_open_right_isOpen.mem_nhds hn
    have hEq : f =ᶠ[𝓝 z] (fun w=>K (v (nativeHoferSourceMirror w))) :=
      hzRight.mono (fun _ hw=>if_neg (not_le.mpr hw))
    have hD := K.hasFDerivAt.comp z ((hv y hy).1.hasFDerivAt.comp z nativeHoferSourceMirror.hasFDerivAt)
    have hDF := (hD.congr_of_eventuallyEq hEq).fderiv
    change ‖fderiv ℝ f z‖≤B
    rw [hDF]
    calc
      ‖K.comp ((fderiv ℝ v y).comp nativeHoferSourceMirror)‖≤
          ‖K‖*‖(fderiv ℝ v y).comp nativeHoferSourceMirror‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _≤‖(fderiv ℝ v y).comp nativeHoferSourceMirror‖ := by
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hK (norm_nonneg ((fderiv ℝ v y).comp nativeHoferSourceMirror))
      _≤‖fderiv ℝ v y‖*‖nativeHoferSourceMirror‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _≤‖fderiv ℝ v y‖ := mul_le_of_le_one_right (norm_nonneg _) hM
      _≤B := (hv y hy).2

#print axioms native_hofer_Cayley_multiplier_norm_le
#print axioms actual_native_hofer_Cayley_world_derivative_norm_le_scale
#print axioms actual_native_hofer_Cayley_pullback_true_gradient_cap
#print axioms native_hofer_CR_source_mirror_in_fixed_open_window
#print axioms actual_native_hofer_Cayley_gradient_cap_survives_true_reflection
end CannasHarness.Smooth.Ch11HoferNativeBoundary
