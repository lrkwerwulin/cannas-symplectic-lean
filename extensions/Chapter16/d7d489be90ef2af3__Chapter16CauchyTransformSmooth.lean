import CannasHarness.Chapter16CauchyKernel
import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The actual normalized Cauchy convolution for arbitrary compactly
supported real-smooth scalar data is genuinely C∞, including parameters
with common compact support. Its actual real derivative and bar-partial
transfer identities are proved. T(bar-partial a)=a is NOT proved here. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
open Set MeasureTheory
open scoped ContDiff Convolution
namespace CannasHarness.Smooth.Ch16CauchyTransformSmooth
open Ch16CauchyKernel

def complexMul : ℂ →L[ℝ] ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ

def cauchyTransform (a : ℂ → ℂ) : ℂ → ℂ := cauchyKernel ⋆[complexMul,volume] a

/-- The defining actual scalar Lebesgue integral really exists. -/
theorem transform_integrable (a : ℂ → ℂ) (hc : HasCompactSupport a)
    (ha : Continuous a) (z : ℂ) :
    Integrable (fun w : ℂ => cauchyKernel w * a (z-w)) volume :=
  hc.convolutionExists_right complexMul kernel_locallyIntegrable ha z

/-- The singular kernel creates no unproved regularity premise. -/
theorem transform_contDiff (a : ℂ → ℂ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) : ContDiff ℝ ∞ (cauchyTransform a) :=
  hc.contDiff_convolution_right complexMul kernel_locallyIntegrable ha

def derivativeConvolution (a : ℂ → ℂ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (cauchyKernel ⋆[complexMul.precompR ℂ,volume] (fderiv ℝ a)) z

/-- Actual derivative transfer to the smooth data, never differentiation
of 1/z through its singularity. -/
theorem transform_hasFDerivAt (a : ℂ → ℂ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) (z : ℂ) :
    HasFDerivAt (cauchyTransform a) (derivativeConvolution a z) z :=
  hc.hasFDerivAt_convolution_right complexMul kernel_locallyIntegrable (contDiff_infty.mp ha 1) z

/-- True bar-partial transfer identity. This is NOT the missing
fundamental-solution identity T(bar-partial a)=a. -/
theorem transform_dbar_transfer (a : ℂ → ℂ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) (z : ℂ) :
    dbarScalar (cauchyTransform a) z = cauchyTransform (dbarScalar a) z := by
  have ha1 : ContDiff ℝ 1 a := contDiff_infty.mp ha 1
  have hi := (hc.fderiv ℝ).convolutionExists_right (complexMul.precompR ℂ)
    kernel_locallyIntegrable (ha1.continuous_fderiv one_ne_zero) z
  unfold dbarScalar
  rw [(transform_hasFDerivAt a hc ha z).fderiv]
  change dbarDerivative (∫ w : ℂ, (complexMul (cauchyKernel w)).comp (fderiv ℝ a (z-w))) =
    ∫ w : ℂ, cauchyKernel w * dbarDerivative (fderiv ℝ a (z-w))
  have hi' : Integrable (fun w : ℂ => (complexMul (cauchyKernel w)).comp (fderiv ℝ a (z-w))) volume := hi
  rw [← dbarDerivative.integral_comp_comm hi']
  apply integral_congr_ae
  filter_upwards with w
  rw [dbarDerivative_apply,dbarDerivative_apply]
  change (1/2 : ℂ) * (cauchyKernel w * (fderiv ℝ a (z-w) 1) +
      Complex.I * (cauchyKernel w * (fderiv ℝ a (z-w) Complex.I))) =
    cauchyKernel w * ((1/2 : ℂ) *
      (fderiv ℝ a (z-w) 1 + Complex.I * fderiv ℝ a (z-w) Complex.I))
  ring

/-- Native joint smoothness in arbitrary real auxiliary parameters,
with an actual common compact support of the original smooth data. -/
theorem transform_parameter_contDiff {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {S : Set P} {K : Set ℂ} (hS : IsOpen S) (hK : IsCompact K) (a : P → ℂ → ℂ)
    (hSupport : ∀ p z, p ∈ S → z ∉ K → a p z = 0)
    (ha : ContDiffOn ℝ ∞ (fun q : P × ℂ => a q.1 q.2) (S ×ˢ univ)) :
    ContDiffOn ℝ ∞ (fun q : P × ℂ => cauchyTransform (a q.1) q.2) (S ×ˢ univ) :=
  MeasureTheory.contDiffOn_convolution_right_with_param complexMul hS hK hSupport
    kernel_locallyIntegrable ha

#print axioms transform_integrable
#print axioms transform_contDiff
#print axioms transform_hasFDerivAt
#print axioms transform_dbar_transfer
#print axioms transform_parameter_contDiff
end CannasHarness.Smooth.Ch16CauchyTransformSmooth
