import CannasHarness.Chapter11HoferNativeCRKernelWeightedSquareMass

/-! Whole-space Young inequality for the very same Bochner convolution
on the physical product of the two real Lebesgue measures. The vector
datum only belongs to L² and the scalar kernel only to L¹. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12300000
set_option synthInstance.maxHeartbeats 720000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal Convolution
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRWholeKernel (q : P→W) (η : P→ℝ) : P→W :=
  q ⋆[nativeHoferCRKernelApplyRight,ν] η

private theorem whole_memLp_two_of_norm_sq (q : P→W) (hq : AEStronglyMeasurable q ν)
    (hsq : Integrable (fun x=>‖q x‖^2) ν) : MemLp q 2 ν := by
  have h : MemLp (fun x=>‖q x‖^((2:ℝ≥0∞).toReal)) ((2:ℝ≥0∞)/2) ν := by
    have hReal : (2:ℝ≥0∞).toReal=2 := by norm_num
    have hDiv : ((2:ℝ≥0∞)/2)=1 := ENNReal.div_self (by norm_num) (by simp)
    rw [hReal,hDiv]
    simpa only [Real.rpow_two] using memLp_one_iff_integrable.mpr hsq
  exact (memLp_norm_rpow_iff hq (p:=(2:ℝ≥0∞)) (q:=(2:ℝ≥0∞)) (by norm_num) (by simp)).mp h

private theorem integrable_weighted_norm_of_square
    (q : P→W) (hq : AEStronglyMeasurable q ν) (η : P→ℝ) (hη : Integrable η ν)
    (x : P) (hSq : Integrable (fun y=>‖η (x-y)‖*‖q y‖^2) ν) :
    Integrable (fun y=>‖η (x-y)‖*‖q y‖) ν := by
  have hb : Integrable (fun y=>‖η (x-y)‖) ν := hη.norm.comp_sub_left x
  have hM : AEStronglyMeasurable (fun y=>‖η (x-y)‖*‖q y‖) ν :=
    hb.aestronglyMeasurable.mul hq.norm
  apply (hb.add hSq).mono' hM
  apply ae_of_all
  intro y
  change ‖‖η (x-y)‖*‖q y‖‖≤‖η (x-y)‖+‖η (x-y)‖*‖q y‖^2
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),←mul_one_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖q y‖-1)]) (norm_nonneg _)

/-- Genuine global L² × L¹ boundedness on the same physical measure,
with a.e. existence of the actual Bochner rows and literal norm integral. -/
theorem native_hofer_CR_whole_L2_kernel_Young
    (q : P→W) (hq : MemLp q 2 ν) (η : P→ℝ) (hη : Integrable η ν) :
    let u := nativeHoferCRWholeKernel q η
    let M := ∫ y,‖η y‖ ∂ν
    (∀ᵐ x ∂ν,Integrable (fun y=>η (x-y) • q y) ν) ∧ MemLp u 2 ν ∧
    (∫ x,‖u x‖^2 ∂ν)≤M^2*(∫ y,‖q y‖^2 ∂ν) ∧
    Real.sqrt (∫ x,‖u x‖^2 ∂ν)≤M*Real.sqrt (∫ y,‖q y‖^2 ∂ν) := by
  dsimp only
  let u := nativeHoferCRWholeKernel q η
  let M := ∫ y,‖η y‖ ∂ν
  let a := fun y : P=>‖q y‖^2
  let b := fun y : P=>‖η y‖
  let L : ℝ→L[ℝ]ℝ→L[ℝ]ℝ := ContinuousLinearMap.mul ℝ ℝ
  let w := a ⋆[L,ν] b
  have ha : Integrable a ν := MemLp.integrable_norm_pow (p:=2) hq (by decide)
  have hb : Integrable b ν := hη.norm
  have hM₀ : 0≤M := integral_nonneg (fun _=>norm_nonneg _)
  have hw : Integrable w ν := ha.integrable_convolution L hb
  have hwMass : (∫ x,w x ∂ν)=(∫ y,‖q y‖^2 ∂ν)*M := integral_convolution L ha hb
  have hRows : ∀ᵐ x ∂ν,Integrable (fun y=>‖η (x-y)‖*‖q y‖^2) ν := by
    filter_upwards [ha.ae_convolution_exists (L:=L) hb] with x hx
    have h := hx.integrable
    change Integrable (fun y=>‖q y‖^2*‖η (x-y)‖) ν at h
    simpa only [mul_comm] using h
  have hRowV : ∀ᵐ x ∂ν,Integrable (fun y=>η (x-y) • q y) ν := by
    filter_upwards [hRows] with x hx
    have hW := integrable_weighted_norm_of_square q hq.aestronglyMeasurable η hη x hx
    have hMeas := hq.aestronglyMeasurable.convolution_integrand_snd nativeHoferCRKernelApplyRight
      hη.aestronglyMeasurable x
    change AEStronglyMeasurable (fun y=>η (x-y) • q y) ν at hMeas
    apply hW.mono' hMeas
    exact ae_of_all _ (fun y=>le_of_eq (norm_smul _ _))
  have hu : AEStronglyMeasurable u ν := by
    change AEStronglyMeasurable
      (fun x=>∫ y,nativeHoferCRKernelApplyRight (q y) (η (x-y)) ∂ν) ν
    exact (hq.aestronglyMeasurable.convolution_integrand nativeHoferCRKernelApplyRight
      hη.aestronglyMeasurable).integral_prod_right'
  have hBound : ∀ᵐ x ∂ν,‖u x‖^2≤M*w x := by
    filter_upwards [hRows] with x hx
    let B : P→ℝ := fun y=>‖η (x-y)‖
    have hB : Integrable B ν := hη.norm.comp_sub_left x
    have hW := integrable_weighted_norm_of_square q hq.aestronglyMeasurable η hη x hx
    have hIB : (∫ y,B y ∂ν)=M := integral_sub_left_eq_self b ν x
    have hIS : (∫ y,B y*‖q y‖^2 ∂ν)=w x := by
      rw [show w x=∫ y,‖q y‖^2*‖η (x-y)‖ ∂ν from rfl]
      simp only [B,mul_comm]
    have hPt : ‖u x‖≤∫ y,B y*‖q y‖ ∂ν := by
      change ‖∫ y,η (x-y) • q y ∂ν‖≤_
      simpa only [norm_smul] using norm_integral_le_integral_norm (fun y=>η (x-y) • q y)
    have hSq := native_hofer_CR_weighted_scalar_integral_square_le ν
      (fun y=>‖q y‖) B (fun y=>norm_nonneg _) hB hW hx
    rw [hIB,hIS] at hSq
    exact (pow_le_pow_left₀ (norm_nonneg _) hPt 2).trans hSq
  have hDom := hw.const_mul M
  have hI : Integrable (fun x=>‖u x‖^2) ν := by
    apply hDom.mono' (hu.norm.pow 2)
    filter_upwards [hBound] with x hx
    change ‖(‖u x‖^2)‖≤_
    rwa [Real.norm_of_nonneg (sq_nonneg _)]
  have hSquare : (∫ x,‖u x‖^2 ∂ν)≤M^2*(∫ y,‖q y‖^2 ∂ν) := by
    calc
      _≤∫ x,M*w x ∂ν := integral_mono_ae hI hDom hBound
      _=_ := by rw [integral_const_mul,hwMass]; ring
  refine ⟨hRowV,whole_memLp_two_of_norm_sq u hu hI,hSquare,?_⟩
  calc
    _≤Real.sqrt (M^2*(∫ y,‖q y‖^2 ∂ν)) := Real.sqrt_le_sqrt hSquare
    _=_ := by rw [Real.sqrt_mul (sq_nonneg M),Real.sqrt_sq_eq_abs,abs_of_nonneg hM₀]

#print axioms native_hofer_CR_whole_L2_kernel_Young
end CannasHarness.Smooth.Ch11HoferNativeBoundary
