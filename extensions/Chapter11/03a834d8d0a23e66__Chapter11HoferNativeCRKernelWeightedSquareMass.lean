import CannasHarness.Chapter11HoferNativeCRWeightedScalarSquare

/-! True weighted kernel estimates on the original product
Lebesgue measure. The squared jet is integrated as L¹ data,
without assuming the L² jet is essentially bounded. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14900000
set_option synthInstance.maxHeartbeats 750000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal Convolution
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRKernelWeightedScalar (p : P) (ε : ℝ) (g : P→ℝ) (η : P→ℝ) (x : P) : ℝ :=
  ∫ y,‖η (x-y)‖*g y ∂(Measure.restrict ν (ball p ε))

theorem native_hofer_CR_kernel_L1_scalar_weighted_total_mass
    (p : P) (ε : ℝ) (g : P→ℝ) (hg : Integrable g (Measure.restrict ν (ball p ε)))
    (η : P→ℝ) (hη : Continuous η) (hηc : HasCompactSupport η) :
    Integrable (nativeHoferCRKernelWeightedScalar p ε g η) ν ∧
      (∫ x,nativeHoferCRKernelWeightedScalar p ε g η x ∂ν)=
      (∫ y,g y ∂(Measure.restrict ν (ball p ε)))*(∫ y,‖η y‖ ∂ν) := by
  let a : P→ℝ := (ball p ε).indicator g
  let b : P→ℝ := fun y=>‖η y‖
  let L : ℝ→L[ℝ]ℝ→L[ℝ]ℝ := ContinuousLinearMap.mul ℝ ℝ
  have ha : Integrable a ν := (integrable_indicator_iff measurableSet_ball).mpr hg
  have hb : Integrable b ν := hη.norm.integrable_of_hasCompactSupport hηc.norm
  have hConv : nativeHoferCRKernelWeightedScalar p ε g η=(a ⋆[L,ν] b) := by
    funext x
    rw [nativeHoferCRKernelWeightedScalar,convolution_def,←integral_indicator measurableSet_ball]
    apply integral_congr_ae (ae_of_all _ (fun y=>?_))
    change (ball p ε).indicator (fun y=>‖η (x-y)‖*g y) y=a y*b (x-y)
    by_cases hy : y∈ball p ε
    · simp [a,b,hy,mul_comm]
    · simp [a,hy]
  rw [hConv]
  refine ⟨ha.integrable_convolution L hb,?_⟩
  rw [integral_convolution L ha hb]
  change (∫ y,a y ∂ν)*(∫ y,‖η y‖ ∂ν)=_
  rw [show (∫ y,a y ∂ν)=_ from integral_indicator measurableSet_ball]

theorem native_hofer_CR_translated_kernel_nonnegative_mass_le
    (p x : P) (ε : ℝ) (η : P→ℝ) (hη : Continuous η) (hηc : HasCompactSupport η) :
    Integrable (fun y=>‖η (x-y)‖) (Measure.restrict ν (ball p ε)) ∧
      (∫ y,‖η (x-y)‖ ∂(Measure.restrict ν (ball p ε)))≤∫ y,‖η y‖ ∂ν := by
  have hi : Integrable (fun y=>‖η y‖) ν := hη.norm.integrable_of_hasCompactSupport hηc.norm
  have hi' : Integrable (fun y=>‖η (x-y)‖) ν := hi.comp_sub_left x
  refine ⟨hi'.mono_measure Measure.restrict_le_self,?_⟩
  calc
    _≤∫ y,‖η (x-y)‖ ∂ν := setIntegral_le_integral hi' (ae_of_all _ (fun _=>norm_nonneg _))
    _=_ := integral_sub_left_eq_self (fun y=>‖η y‖) ν x

theorem native_hofer_CR_kernel_weighted_norm_sq_le_mass
    (p x : P) (ε : ℝ) (V : P→W) (hV : MemLp V 2 (Measure.restrict ν (ball p ε)))
    (η : P→ℝ) (hη : Continuous η) (hηc : HasCompactSupport η) :
    (nativeHoferCRKernelWeightedNorm p ε V η x)^2≤
      (∫ y,‖η y‖ ∂ν)*nativeHoferCRKernelWeightedScalar p ε (fun y=>‖V y‖^2) η x := by
  let μ := Measure.restrict ν (ball p ε)
  let a : P→ℝ := fun y=>‖V y‖
  let b : P→ℝ := fun y=>‖η (x-y)‖
  haveI : IsFiniteMeasure μ :=
    isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=ε)).ne
  have hb₀ : 0≤b := fun _=>norm_nonneg _
  have hηB : Continuous b := hη.norm.comp (continuous_const.sub continuous_id)
  have ha : Integrable a μ := (hV.integrable (by norm_num)).norm
  have ha2 : Integrable (fun y=>a y^2) μ := MemLp.integrable_norm_pow (p:=2) hV (by decide)
  obtain ⟨M,hM⟩ := hηc.exists_bound_of_continuousOn hη.continuousOn
  have hbd : ∀ᵐ y ∂μ,‖b y‖≤max 0 M := by
    apply ae_of_all
    intro y
    change ‖‖η (x-y)‖‖≤_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    by_cases h : x-y∈tsupport η
    · exact (hM (x-y) h).trans (le_max_right _ _)
    · rw [image_eq_zero_of_notMem_tsupport h,norm_zero]
      exact le_max_left _ _
  have hab := ha.bdd_mul hηB.aestronglyMeasurable hbd
  have haab := ha2.bdd_mul hηB.aestronglyMeasurable hbd
  obtain ⟨hb,hbm⟩ := native_hofer_CR_translated_kernel_nonnegative_mass_le p x ε η hη hηc
  have hnon : 0≤∫ y,b y*a y^2 ∂μ :=
    integral_nonneg (fun y=>mul_nonneg (hb₀ y) (sq_nonneg _))
  have hs := native_hofer_CR_weighted_scalar_integral_square_le μ a b hb₀ hb hab haab
  exact hs.trans (mul_le_mul_of_nonneg_right hbm hnon)

theorem native_hofer_CR_kernel_squared_jet_mass
    (p : P) (ε : ℝ) (V : P→W) (hV : MemLp V 2 (Measure.restrict ν (ball p ε)))
    (η : P→ℝ) (hη : Continuous η) (hηc : HasCompactSupport η) :
    let w := nativeHoferCRKernelWeightedScalar p ε (fun y=>‖V y‖^2) η
    (∀ x,0≤w x) ∧ Integrable w ν ∧
      (∫ x,w x ∂ν)=
       (∫ y,‖V y‖^2 ∂(Measure.restrict ν (ball p ε)))*(∫ y,‖η y‖ ∂ν) := by
  refine ⟨fun x=>integral_nonneg (fun y=>mul_nonneg (norm_nonneg (η (x-y))) (sq_nonneg _)),?_⟩
  exact native_hofer_CR_kernel_L1_scalar_weighted_total_mass p ε _ (MemLp.integrable_norm_pow (p:=2) hV (by decide))
    η hη hηc

#print axioms native_hofer_CR_kernel_L1_scalar_weighted_total_mass
#print axioms native_hofer_CR_kernel_weighted_norm_sq_le_mass
#print axioms native_hofer_CR_kernel_squared_jet_mass
end CannasHarness.Smooth.Ch11HoferNativeBoundary
