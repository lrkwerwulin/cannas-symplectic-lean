import CannasHarness.Chapter11HoferNativeRealLpTwoTests

/-! Actual linearity in the C¹ scalar test. The derivative of the
curve is unchanged; with the original rectangle inside the smooth
source, each true test-derivative integrand is integrable. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14600000
set_option synthInstance.maxHeartbeats 700000
noncomputable section
open Set Metric MeasureTheory Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "W" => P×P

theorem native_hofer_CR_second_distribution_test_integrable
    (f : P→W) {U : Set P} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (a b c d : ℝ) (hR : nativeHoferCRClosedRectangle a b c d⊆U)
    (ℓ : W→L[ℝ]ℝ) (e v : P) (φ : P→ℝ) (hφ : ContDiff ℝ 1 φ) :
    Integrable (fun z=>ℓ (fderiv ℝ f z e)*fderiv ℝ φ z v)
      (nativeHoferCRRectMeasure a b c d) := by
  have hD := (hf.continuousOn_fderiv_of_isOpen hU le_rfl).mono hR
  have hK : ContinuousOn (fun z=>ℓ (fderiv ℝ f z e)) (nativeHoferCRClosedRectangle a b c d) :=
    ℓ.continuous.comp_continuousOn (hD.clm_apply continuousOn_const)
  exact native_hofer_CR_rectangle_integrable a b c d _
    (hK.mul (native_hofer_CR_C1_partial_continuous φ hφ v).continuousOn)

def nativeHoferCRLocalSecondPairingLinear
    (f : P→W) {U : Set P} (hU : IsOpen U) (hf : ContDiffOn ℝ 1 f U)
    (a b c d : ℝ) (hR : nativeHoferCRClosedRectangle a b c d⊆U)
    (S : Set P) (ℓ : W→L[ℝ]ℝ) (e v : P) :
    nativeHoferCRLocalScalarTests S →ₗ[ℝ] ℝ where
  toFun φ := nativeHoferCRSecondDistributionPairing f ℓ e v φ a b c d
  map_add' φ ψ := by
    let μ := nativeHoferCRRectMeasure a b c d
    let F (z : P) := ℓ (fderiv ℝ f z e)
    have hφ : ContDiff ℝ 1 (φ : P→ℝ) ∧ tsupport (φ : P→ℝ)⊆S := φ.property
    have hψ : ContDiff ℝ 1 (ψ : P→ℝ) ∧ tsupport (ψ : P→ℝ)⊆S := ψ.property
    let G : P→ℝ := fun z=>F z*fderiv ℝ (φ : P→ℝ) z v
    let H : P→ℝ := fun z=>F z*fderiv ℝ (ψ : P→ℝ) z v
    change -(∫ z,F z*fderiv ℝ ((φ : P→ℝ)+(ψ : P→ℝ)) z v ∂μ)=
      -(∫ z,G z ∂μ)+ -(∫ z,H z ∂μ)
    have hEq : (fun z=>F z*fderiv ℝ ((φ : P→ℝ)+(ψ : P→ℝ)) z v)=
        fun z=>G z+H z := by
      funext z
      rw [fderiv_add (hφ.1.differentiable one_ne_zero z) (hψ.1.differentiable one_ne_zero z)]
      simp only [G,H,add_apply,mul_add]
    have hG : Integrable G μ :=
      native_hofer_CR_second_distribution_test_integrable f hU hf a b c d hR ℓ e v φ hφ.1
    have hH : Integrable H μ :=
      native_hofer_CR_second_distribution_test_integrable f hU hf a b c d hR ℓ e v ψ hψ.1
    rw [hEq,integral_add hG hH]
    ring
  map_smul' k φ := by
    let μ := nativeHoferCRRectMeasure a b c d
    let F (z : P) := ℓ (fderiv ℝ f z e)
    let G : P→ℝ := fun z=>F z*fderiv ℝ (φ : P→ℝ) z v
    have hφ : ContDiff ℝ 1 (φ : P→ℝ) ∧ tsupport (φ : P→ℝ)⊆S := φ.property
    change -(∫ z,F z*fderiv ℝ (k • (φ : P→ℝ)) z v ∂μ)=k • (-(∫ z,G z ∂μ))
    have hEq : (fun z=>F z*fderiv ℝ (k • (φ : P→ℝ)) z v)=fun z=>k*G z := by
      funext z
      rw [fderiv_const_smul (hφ.1.differentiable one_ne_zero z)]
      simp only [G,smul_apply,smul_eq_mul]
      ring
    rw [hEq,integral_const_mul,smul_eq_mul]
    ring
#print axioms nativeHoferCRLocalSecondPairingLinear
end CannasHarness.Smooth.Ch11HoferNativeBoundary
