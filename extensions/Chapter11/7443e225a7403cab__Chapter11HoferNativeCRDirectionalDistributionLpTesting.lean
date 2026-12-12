import CannasHarness.Chapter11HoferNativeCRDifferenceAdjointTestLimit
import CannasHarness.Chapter11HoferNativeRealRieszFromClosedKernel

/-! Genuine scalar C¹ tests embedded in real Lp(2) on a ball,
and the actual directional distribution functional of an L² field.
No differentiability of the field is assumed. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 18000000
set_option synthInstance.maxHeartbeats 950000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology ENNReal InnerProductSpace
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)
local instance : Fact (1≤(2:ℝ≥0∞)) := ⟨by norm_num⟩

theorem native_hofer_CR_ball_test_memLp_two
    (p : P) (γ : ℝ) (φ : nativeHoferCRLocalScalarTests (ball p γ)) :
    MemLp (φ : P→ℝ) 2 (Measure.restrict ν (ball p γ)) := by
  let μ := Measure.restrict ν (ball p γ)
  letI : IsFiniteMeasureOnCompacts μ := by dsimp [μ]; infer_instance
  have hφ : ContDiff ℝ 1 (φ : P→ℝ) ∧ tsupport (φ : P→ℝ)⊆ball p γ := φ.property
  have hK : HasCompactSupport (φ : P→ℝ) := (isCompact_closedBall p γ).of_isClosed_subset
    (isClosed_tsupport _) (hφ.2.trans ball_subset_closedBall)
  exact hφ.1.continuous.memLp_of_hasCompactSupport hK

def nativeHoferCRBallTestToRealLp (p : P) (γ : ℝ) :
    nativeHoferCRLocalScalarTests (ball p γ)→ₗ[ℝ]
      NativeHoferCRRealLpTwo (Measure.restrict ν (ball p γ)) where
  toFun φ := (native_hofer_CR_ball_test_memLp_two p γ φ).toLp (φ : P→ℝ)
  map_add' φ ψ := MemLp.toLp_add (native_hofer_CR_ball_test_memLp_two p γ φ)
    (native_hofer_CR_ball_test_memLp_two p γ ψ)
  map_smul' k φ := MemLp.toLp_const_smul k (native_hofer_CR_ball_test_memLp_two p γ φ)

theorem native_hofer_CR_ball_test_smul_L2_field_integrable
    (p : P) (γ : ℝ) (φ : P→ℝ) (hφ : Continuous φ) (hS : tsupport φ⊆ball p γ)
    (u : P→W) (hu : MemLp u 2 (Measure.restrict ν (ball p γ))) :
    Integrable (fun z=>φ z • u z) (Measure.restrict ν (ball p γ)) := by
  let μ := Measure.restrict ν (ball p γ)
  haveI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (measure_ball_lt_top (μ:=ν) (x:=p) (r:=γ)).ne
  have hK : HasCompactSupport φ := (isCompact_closedBall p γ).of_isClosed_subset
    (isClosed_tsupport _) (hS.trans ball_subset_closedBall)
  exact native_hofer_CR_compact_test_memLp_two_integrable μ φ hφ hK u hu

theorem native_hofer_CR_ball_directional_test_field_integrable
    (p : P) (γ : ℝ) (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) (hS : tsupport φ⊆ball p γ)
    (u : P→W) (hu : MemLp u 2 (Measure.restrict ν (ball p γ))) (e : P) :
    Integrable (fun z=>fderiv ℝ φ z e • u z) (Measure.restrict ν (ball p γ)) :=
  native_hofer_CR_ball_test_smul_L2_field_integrable p γ _
    (native_hofer_CR_C1_partial_continuous φ hφ e) ((tsupport_fderiv_apply_subset ℝ e).trans hS) u hu

private theorem native_hofer_CR_scalar_directional_test_integrable
    (p : P) (γ : ℝ) (u : P→W) (hu : MemLp u 2 (Measure.restrict ν (ball p γ)))
    (ℓ : W→L[ℝ]ℝ) (e : P) (φ : nativeHoferCRLocalScalarTests (ball p γ)) :
    Integrable (fun z=>ℓ (u z)*fderiv ℝ (φ : P→ℝ) z e) (Measure.restrict ν (ball p γ)) := by
  have hf : ContDiff ℝ 1 (φ : P→ℝ) ∧ tsupport (φ : P→ℝ)⊆ball p γ := φ.property
  have hh := ℓ.integrable_comp (native_hofer_CR_ball_directional_test_field_integrable p γ φ hf.1 hf.2 u hu e)
  simpa only [Function.comp_def,map_smul,smul_eq_mul,mul_comm] using hh

def nativeHoferCRDirectionalDistributionLinear
    (p : P) (γ : ℝ) (u : P→W) (hu : MemLp u 2 (Measure.restrict ν (ball p γ)))
    (ℓ : W→L[ℝ]ℝ) (e : P) : nativeHoferCRLocalScalarTests (ball p γ)→ₗ[ℝ]ℝ where
  toFun φ := -(∫ z in ball p γ,ℓ (u z)*fderiv ℝ (φ : P→ℝ) z e ∂ν)
  map_add' φ ψ := by
    let μ := Measure.restrict ν (ball p γ)
    let G : P→ℝ := fun z=>ℓ (u z)*fderiv ℝ (φ : P→ℝ) z e
    let H : P→ℝ := fun z=>ℓ (u z)*fderiv ℝ (ψ : P→ℝ) z e
    have hφ : ContDiff ℝ 1 (φ : P→ℝ) ∧ tsupport (φ : P→ℝ)⊆ball p γ := φ.property
    have hψ : ContDiff ℝ 1 (ψ : P→ℝ) ∧ tsupport (ψ : P→ℝ)⊆ball p γ := ψ.property
    change -(∫ z,ℓ (u z)*fderiv ℝ ((φ : P→ℝ)+(ψ : P→ℝ)) z e ∂μ)=
      -(∫ z,G z ∂μ)+ -(∫ z,H z ∂μ)
    have hEq : (fun z=>ℓ (u z)*fderiv ℝ ((φ : P→ℝ)+(ψ : P→ℝ)) z e)=fun z=>G z+H z := by
      funext z
      rw [fderiv_add (hφ.1.differentiable one_ne_zero z) (hψ.1.differentiable one_ne_zero z)]
      simp only [G,H,add_apply,mul_add]
    have hG : Integrable G μ := native_hofer_CR_scalar_directional_test_integrable p γ u hu ℓ e φ
    have hH : Integrable H μ := native_hofer_CR_scalar_directional_test_integrable p γ u hu ℓ e ψ
    rw [hEq,integral_add hG hH]
    ring
  map_smul' k φ := by
    let μ := Measure.restrict ν (ball p γ)
    let G : P→ℝ := fun z=>ℓ (u z)*fderiv ℝ (φ : P→ℝ) z e
    have hφ : ContDiff ℝ 1 (φ : P→ℝ) ∧ tsupport (φ : P→ℝ)⊆ball p γ := φ.property
    change -(∫ z,ℓ (u z)*fderiv ℝ (k • (φ : P→ℝ)) z e ∂μ)=k • (-(∫ z,G z ∂μ))
    have hEq : (fun z=>ℓ (u z)*fderiv ℝ (k • (φ : P→ℝ)) z e)=fun z=>k*G z := by
      funext z
      rw [fderiv_const_smul (hφ.1.differentiable one_ne_zero z)]
      simp only [G,smul_apply,smul_eq_mul]
      ring
    rw [hEq,integral_const_mul,smul_eq_mul]
    ring

theorem native_hofer_CR_real_L2_product_pairing_bound
    (μ : Measure P) (x y : P→ℝ) (hx : MemLp x 2 μ) (hy : MemLp y 2 μ) :
    ‖∫ z,x z*y z ∂μ‖≤‖hx.toLp x‖*‖hy.toLp y‖ := by
  let X := hx.toLp x
  let Y := hy.toLp y
  letI := nativeHoferRealLpTwoInnerProductSpace μ
  have he : (∫ z,x z*y z ∂μ)=⟪X,Y⟫_ℝ := by
    rw [native_hofer_real_Lp_two_inner_is_integral_product]
    apply integral_congr_ae
    filter_upwards [hx.coeFn_toLp,hy.coeFn_toLp] with z hz hyz
    change x z*y z=X z*Y z
    exact congrArg₂ (·*·) hz.symm hyz.symm
  rw [he]
  exact norm_inner_le_norm X Y

#print axioms nativeHoferCRBallTestToRealLp
#print axioms nativeHoferCRDirectionalDistributionLinear
#print axioms native_hofer_CR_real_L2_product_pairing_bound
end CannasHarness.Smooth.Ch11HoferNativeBoundary
