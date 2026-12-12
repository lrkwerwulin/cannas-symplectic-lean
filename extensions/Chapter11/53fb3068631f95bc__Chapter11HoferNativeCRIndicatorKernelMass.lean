import CannasHarness.Chapter11HoferNativeCRActualWholeNormalizedSmoothing

/-! Actual compact-indicator convolution: literal integral, mass
conservation, values in [0,1], and a true geometric support bound. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12600000
set_option synthInstance.maxHeartbeats 760000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal Convolution
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRScalarIndicatorKernel (K : Set P) (η : P→ℝ) : P→ℝ :=
  K.indicator (1:P→ℝ) ⋆[(ContinuousLinearMap.mul ℝ ℝ),ν] η

theorem native_hofer_CR_scalar_indicator_kernel_eq_integral
    (K : Set P) (hK : MeasurableSet K) (η : P→ℝ) (x : P) :
    nativeHoferCRScalarIndicatorKernel K η x=(∫ y in K,η (x-y) ∂ν) := by
  rw [nativeHoferCRScalarIndicatorKernel,convolution_def,←integral_indicator hK]
  apply integral_congr_ae (ae_of_all _ (fun y=>?_))
  change K.indicator (1:P→ℝ) y*η (x-y)=K.indicator (fun z=>η (x-z)) y
  by_cases hy : y∈K <;> simp [hy]

theorem native_hofer_CR_vector_indicator_kernel_factor
    (K : Set P) (hK : MeasurableSet K) (η : P→ℝ) (c : W) (x : P) :
    nativeHoferCRWholeKernel (K.indicator (fun _=>c)) η x=
      nativeHoferCRScalarIndicatorKernel K η x • c := by
  rw [native_hofer_CR_scalar_indicator_kernel_eq_integral K hK,←integral_smul_const,
    nativeHoferCRWholeKernel,convolution_def,←integral_indicator hK]
  apply integral_congr_ae (ae_of_all _ (fun y=>?_))
  change η (x-y) • K.indicator (fun _=>c) y=K.indicator (fun z=>η (x-z) • c) y
  by_cases hy : y∈K <;> simp [hy]

theorem native_hofer_CR_scalar_indicator_kernel_mass_range_support
    (K : Set P) (hK : MeasurableSet K) (hKF : ν K≠(⊤:ℝ≥0∞))
    (η : P→ℝ) (hNN : ∀ x,0≤η x) (h1 : (∫ x,η x ∂ν)=1)
    (ρ : ℝ) (hS : support η⊆ball (0:P) ρ) :
    let v := nativeHoferCRScalarIndicatorKernel K η
    Integrable v ν ∧ (∫ x,v x ∂ν)=Measure.real ν K ∧
      (∀ x,0≤v x ∧ v x≤1) ∧ support v⊆cthickening ρ K := by
  dsimp only
  let v := nativeHoferCRScalarIndicatorKernel K η
  let i := K.indicator (1:P→ℝ)
  let L : ℝ→L[ℝ]ℝ→L[ℝ]ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hIη : Integrable η ν := integrable_of_integral_eq_one h1
  have hIi : Integrable i ν :=
    (integrable_indicator_iff hK).mpr (integrableOn_const hKF)
  have hMass : (∫ x,v x ∂ν)=Measure.real ν K := by
    change (∫ x,(i ⋆[L,ν] η) x ∂ν)=_
    rw [integral_convolution L hIi hIη,h1]
    change (∫ x,i x ∂ν)*1=_
    rw [mul_one,integral_indicator_one hK]
  refine ⟨hIi.integrable_convolution L hIη,hMass,fun x=>?_,?_⟩
  · rw [native_hofer_CR_scalar_indicator_kernel_eq_integral K hK]
    refine ⟨integral_nonneg (fun y=>hNN (x-y)),?_⟩
    calc
      _≤∫ y,η (x-y) ∂ν := setIntegral_le_integral (hIη.comp_sub_left x) (ae_of_all _ (fun y=>hNN (x-y)))
      _=_ := (integral_sub_left_eq_self η ν x).trans h1
  · intro x hx
    by_contra hxc
    apply (mem_support.mp hx)
    rw [native_hofer_CR_scalar_indicator_kernel_eq_integral K hK]
    apply integral_eq_zero_of_ae
    filter_upwards [ae_restrict_mem (μ:=ν) hK] with y hy
    apply notMem_support.mp
    intro hxy
    have hDist : dist x y<ρ := by
      have hh := mem_ball.mp (hS hxy)
      simpa only [dist_eq_norm,sub_zero] using hh
    exact hxc (thickening_subset_cthickening ρ K
      (mem_thickening_iff.mpr ⟨y,hy,hDist⟩))

/-- The L² squared error of a compact scalar indicator is at most twice
the mass of its literal closed outer shell, with true conserved mass. -/
theorem native_hofer_CR_compact_indicator_squared_error_le
    (K : Set P) (hK : IsCompact K) (η : P→ℝ)
    (hNN : ∀ x,0≤η x) (h1 : (∫ x,η x ∂ν)=1)
    (ρ : ℝ) (hS : support η⊆ball (0:P) ρ) :
    let v := nativeHoferCRScalarIndicatorKernel K η
    let i := K.indicator (1:P→ℝ)
    Integrable (fun x=>‖v x-i x‖^2) ν ∧
      (∫ x,‖v x-i x‖^2 ∂ν)≤2*Measure.real ν (cthickening ρ K \ K) := by
  dsimp only
  let v := nativeHoferCRScalarIndicatorKernel K η
  let i := K.indicator (1:P→ℝ)
  let S := cthickening ρ K \ K
  have hKm := hK.measurableSet
  obtain ⟨hvI,hvMass,hv01,hvS⟩ :=
    native_hofer_CR_scalar_indicator_kernel_mass_range_support K hKm hK.measure_ne_top η hNN h1 ρ hS
  have hiI : Integrable i ν :=
    (integrable_indicator_iff hKm).mpr (integrableOn_const hK.measure_ne_top)
  have hAI : Integrable (fun x=>‖v x-i x‖) ν := (hvI.sub hiI).norm
  have hAbs₁ : ∀ x,‖v x-i x‖≤1 := by
    intro x
    have hx := hv01 x
    by_cases hk : x∈K
    · change ‖v x-K.indicator (1:P→ℝ) x‖≤1
      simpa only [indicator_of_mem hk,Pi.one_apply,Real.norm_eq_abs,abs_le] using
        (show -1≤v x-1 ∧ v x-1≤1 from ⟨by linarith [hx.1],by linarith [hx.2]⟩)
    · change ‖v x-K.indicator (1:P→ℝ) x‖≤1
      rw [indicator_of_notMem hk,sub_zero,Real.norm_of_nonneg hx.1]
      exact hx.2
  have hSq_le (x : P) : ‖v x-i x‖^2≤‖v x-i x‖ :=
    by nlinarith [mul_nonneg (norm_nonneg (v x-i x)) (sub_nonneg.mpr (hAbs₁ x))]
  have hSqI : Integrable (fun x=>‖v x-i x‖^2) ν := by
    apply hAI.mono' (hAI.aestronglyMeasurable.pow 2)
    apply ae_of_all
    intro x
    change ‖(‖v x-i x‖^2)‖≤_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact hSq_le x
  have hIn : (∫ x in K,‖v x-i x‖ ∂ν)=∫ x in K,1-v x ∂ν := by
    apply setIntegral_congr_fun hKm
    intro x hx
    change ‖v x-K.indicator (1:P→ℝ) x‖=1-v x
    rw [indicator_of_mem hx,Pi.one_apply,Real.norm_eq_abs,
      abs_of_nonpos (sub_nonpos.mpr (hv01 x).2)]
    ring
  have hOut : (∫ x in Kᶜ,‖v x-i x‖ ∂ν)=∫ x in Kᶜ,v x ∂ν := by
    apply setIntegral_congr_fun hKm.compl
    intro x hx
    change ‖v x-K.indicator (1:P→ℝ) x‖=v x
    rw [indicator_of_notMem (show x∉K from hx),sub_zero,Real.norm_of_nonneg (hv01 x).1]
  have hVol : (∫ _ in K,(1:ℝ) ∂ν)=Measure.real ν K := by rw [setIntegral_const,smul_eq_mul,mul_one]
  have hSplit := integral_add_compl hKm hvI
  have hConserve : (∫ x in K,1-v x ∂ν)=∫ x in Kᶜ,v x ∂ν := by
    have hIK : Integrable (fun _ : P=>(1:ℝ)) (Measure.restrict ν K) :=
      integrableOn_const hK.measure_ne_top
    have hvK : Integrable v (Measure.restrict ν K) := hvI.integrableOn
    rw [integral_sub hIK hvK,hVol]
    change (∫ x in K,v x ∂ν)+(∫ x in Kᶜ,v x ∂ν)=(∫ x,v x ∂ν) at hSplit
    linarith [show (∫ x,v x ∂ν)=Measure.real ν K from hvMass]
  have hSm : MeasurableSet S := isClosed_cthickening.measurableSet.diff hKm
  have hSF : ν S≠(⊤:ℝ≥0∞) :=
    measure_ne_top_of_subset sdiff_subset hK.isBounded.cthickening.measure_lt_top.ne
  have hDom : Integrable (S.indicator (1:P→ℝ)) ν :=
    (integrable_indicator_iff hSm).mpr (integrableOn_const hSF)
  have hOut_le : (∫ x in Kᶜ,v x ∂ν)≤Measure.real ν S := by
    rw [←integral_indicator hKm.compl,←integral_indicator_one hSm]
    apply integral_mono (hvI.indicator hKm.compl) hDom
    intro x
    by_cases hx : x∈K
    · rw [indicator_of_notMem (show x∉Kᶜ from fun hh=>hh hx),
        indicator_of_notMem (show x∉S from fun hh=>hh.2 hx)]
    · rw [indicator_of_mem (show x∈Kᶜ from hx)]
      by_cases ht : x∈cthickening ρ K
      · rw [indicator_of_mem (show x∈S from ⟨ht,hx⟩),Pi.one_apply]
        exact (hv01 x).2
      · rw [notMem_support.mp (fun hh=>ht (hvS hh)),
          indicator_of_notMem (show x∉S from fun hh=>ht hh.1)]
  refine ⟨hSqI,?_⟩
  calc
    _≤∫ x,‖v x-i x‖ ∂ν := integral_mono hSqI hAI hSq_le
    _=2*(∫ x in Kᶜ,v x ∂ν) := by
      rw [←integral_add_compl hKm hAI,hIn,hOut,hConserve]; ring
    _≤_ := mul_le_mul_of_nonneg_left hOut_le (by norm_num)

#print axioms native_hofer_CR_scalar_indicator_kernel_mass_range_support
#print axioms native_hofer_CR_compact_indicator_squared_error_le
end CannasHarness.Smooth.Ch11HoferNativeBoundary
