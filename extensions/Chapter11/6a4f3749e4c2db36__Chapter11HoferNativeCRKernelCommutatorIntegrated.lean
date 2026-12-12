import CannasHarness.Chapter11HoferNativeCRKernelCoefficientCommutator

/-! Integrating the actual pointwise commutator estimate eliminates
the weighted local norm: on the smaller genuine ball the L¹ norm
has a full linear radius factor, with the kernel's literal L¹ mass. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 15500000
set_option synthInstance.maxHeartbeats 770000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal Convolution
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "O" => W→L[ℝ]W
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

def nativeHoferCRKernelWeightedNorm (p : P) (ε : ℝ) (V : P→W) (η : P→ℝ) (x : P) : ℝ :=
  ∫ y,‖η (x-y)‖*‖V y‖ ∂(Measure.restrict ν (ball p ε))

theorem native_hofer_CR_kernel_weighted_norm_total_mass
    (p : P) (ε : ℝ) (V : P→W) (hV : MemLp V 2 (Measure.restrict ν (ball p ε)))
    (η : P→ℝ) (hη : Continuous η) (hηc : HasCompactSupport η) :
    Integrable (nativeHoferCRKernelWeightedNorm p ε V η) ν ∧
      (∫ x,nativeHoferCRKernelWeightedNorm p ε V η x ∂ν)=
      (∫ y,‖V y‖ ∂(Measure.restrict ν (ball p ε)))*(∫ y,‖η y‖ ∂ν) := by
  let a : P→ℝ := (ball p ε).indicator (fun y=>‖V y‖)
  let b : P→ℝ := fun y=>‖η y‖
  let L : ℝ→L[ℝ]ℝ→L[ℝ]ℝ := ContinuousLinearMap.mul ℝ ℝ
  have hi : Integrable (fun y=>‖(ball p ε).indicator V y‖) ν :=
    (native_hofer_CR_kernel_zero_extension_L2_and_L1 p ε V hV).2.norm
  have heq : a=(fun y=>‖(ball p ε).indicator V y‖) := by
    funext y
    by_cases hy : y∈ball p ε <;> simp [a,hy]
  have ha : Integrable a ν := heq ▸ hi
  have hb : Integrable b ν := hη.norm.integrable_of_hasCompactSupport hηc.norm
  have hConv : nativeHoferCRKernelWeightedNorm p ε V η=(a ⋆[L,ν] b) := by
    funext x
    rw [nativeHoferCRKernelWeightedNorm,convolution_def,←integral_indicator measurableSet_ball]
    apply integral_congr_ae (ae_of_all _ (fun y=>?_))
    change (ball p ε).indicator (fun y=>‖η (x-y)‖*‖V y‖) y=a y*b (x-y)
    by_cases hy : y∈ball p ε
    · simp [a,b,hy,mul_comm]
    · simp [a,hy]
  rw [hConv]
  refine ⟨ha.integrable_convolution L hb,?_⟩
  rw [integral_convolution L ha hb]
  change (∫ y,a y ∂ν)*(∫ y,‖η y‖ ∂ν)=_
  rw [show (∫ y,a y ∂ν)=_ from integral_indicator measurableSet_ball]

def nativeHoferCRKernelResidualError
    (p : P) (ε : ℝ) (A : P→O) (q F : P→W) (η : P→ℝ) (x : P) : W :=
  let D := fderiv ℝ (nativeHoferCRLocalSmoothKernel p ε q η) x
  D domainT-A x (D domainS)-nativeHoferCRLocalSmoothKernel p ε F η x

theorem native_hofer_CR_interior_same_coefficient_commutator_L1
    (p : P) (ε : ℝ) (A : P→O) {K : NNReal} (hA : LipschitzOnWith K A (ball p ε))
    (q Hs Ht F : P→W) :
    let μ := Measure.restrict ν (ball p ε)
    MemLp q 2 μ→MemLp Hs 2 μ→MemLp Ht 2 μ→MemLp F 2 μ→
    (∀ ψ : P→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ q Hs ψ domainS)→
    (∀ ψ : P→ℝ,ContDiff ℝ 1 ψ→tsupport ψ⊆ball p ε→
      NativeHoferCRWeakVectorTestIdentity μ q Ht ψ domainT)→
    (∀ᵐ y ∂μ,Ht y-A y (Hs y)=F y)→
    ∀ (η : P→ℝ),ContDiff ℝ ∞ η→∀ ρ≥0,tsupport η⊆closedBall (0:P) ρ→
      let R := nativeHoferCRKernelResidualError p ε A q F η
      let V := ball p (ε-ρ)
      IntegrableOn R V ν ∧
      (∫ x in V,‖R x‖ ∂ν)≤((K:ℝ)*ρ)*(∫ y,‖Hs y‖ ∂μ)*(∫ y,‖η y‖ ∂ν) := by
  dsimp only
  intro hq hHs hHt hF hS hT hEq η hη ρ hρ hηS
  let μ := Measure.restrict ν (ball p ε)
  let Ω := ball p (ε-ρ)
  let R := nativeHoferCRKernelResidualError p ε A q F η
  let w := nativeHoferCRKernelWeightedNorm p ε Hs η
  let C := (K:ℝ)*ρ
  have h₁ : ContDiff ℝ 1 η := hη.of_le (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))
  have hηc : HasCompactSupport η :=
    (isCompact_closedBall (0:P) ρ).of_isClosed_subset (isClosed_tsupport η) hηS
  have hΩB : Ω⊆ball p ε := ball_subset_ball (sub_le_self _ hρ)
  obtain ⟨hwI,hwInt⟩ := native_hofer_CR_kernel_weighted_norm_total_mass p ε Hs hHs η hη.continuous hηc
  have hw₀ (x : P) : 0≤w x :=
    integral_nonneg (fun _=>mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hBound : ∀ᵐ x ∂(Measure.restrict ν Ω),‖R x‖≤C*w x := by
    filter_upwards [ae_restrict_mem (μ:=ν) (measurableSet_ball (x:=p) (ε:=ε-ρ))] with x hx
    have hxc : dist x p+ρ<ε := by
      have h := mem_ball.mp hx
      linarith
    exact (native_hofer_CR_interior_same_coefficient_kernel_residual p ε A hA q Hs Ht F
      hq hHs hHt hF hS hT hEq η h₁ ρ hρ hηS x hxc).2
  have hqC : ContDiff ℝ 1 (nativeHoferCRLocalSmoothKernel p ε q η) :=
    (native_hofer_CR_kernel_smooth_of_L2 p ε q hq η hη hηc).of_le
      (WithTop.coe_le_coe.mpr (show (1:ℕ∞)≤⊤ from le_top))
  have hD := hqC.continuous_fderiv one_ne_zero
  have hFC := (native_hofer_CR_kernel_smooth_of_L2 p ε F hF η hη hηc).continuous
  have hCR : ContinuousOn R Ω := by
    have hDs : ContinuousOn (fun x=>fderiv ℝ (nativeHoferCRLocalSmoothKernel p ε q η) x domainS) Ω :=
      (hD.clm_apply continuous_const).continuousOn
    have hDt : ContinuousOn (fun x=>fderiv ℝ (nativeHoferCRLocalSmoothKernel p ε q η) x domainT) Ω :=
      (hD.clm_apply continuous_const).continuousOn
    exact (hDt.sub ((hA.continuousOn.mono hΩB).clm_apply hDs)).sub hFC.continuousOn
  have hMajor : Integrable (fun x=>C*w x) ν := hwI.const_mul C
  have hMajΩ : Integrable (fun x=>C*w x) (Measure.restrict ν Ω) := hMajor.mono_measure Measure.restrict_le_self
  have hI : Integrable R (Measure.restrict ν Ω) :=
    hMajΩ.mono' (hCR.aestronglyMeasurable measurableSet_ball) hBound
  refine ⟨hI,?_⟩
  calc
    _≤∫ x in Ω,C*w x ∂ν := integral_mono_ae hI.norm hMajΩ hBound
    _≤∫ x,C*w x ∂ν := setIntegral_le_integral hMajor
      (ae_of_all _ (fun x=>mul_nonneg (mul_nonneg K.coe_nonneg hρ) (hw₀ x)))
    _=_ := by rw [integral_const_mul,hwInt]; ring

#print axioms native_hofer_CR_kernel_weighted_norm_total_mass
#print axioms native_hofer_CR_interior_same_coefficient_commutator_L1
end CannasHarness.Smooth.Ch11HoferNativeBoundary
