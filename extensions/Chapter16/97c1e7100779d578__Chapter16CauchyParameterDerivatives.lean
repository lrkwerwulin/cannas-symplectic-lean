import CannasHarness.Chapter16OneVariableDbarSolver

/-! Actual parameter bar-partial derivatives commute with the genuine
Cauchy transform; compact supports and derivative integrability are proved.
The parameter space may have arbitrary complex dimension. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric Topology
open scoped ContDiff Convolution
namespace CannasHarness.Smooth.Ch16CauchyParameterDerivatives
open Ch16CauchyKernel Ch16CauchyTransformSmooth
variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P]

def parameterDbarOperator (v : P) : ((P × ℂ) →L[ℝ] ℂ) →L[ℝ] ℂ :=
  (1/2 : ℝ) • ((ContinuousLinearMap.apply ℝ ℂ (v,0)) +
    Complex.I • (ContinuousLinearMap.apply ℝ ℂ (Complex.I • v,0)))

def parameterDbar (a : P → ℂ → ℂ) (v : P) (p : P) (z : ℂ) : ℂ :=
  parameterDbarOperator v (fderiv ℝ (Function.uncurry a) (p,z))

theorem parameterDbarOperator_apply (v : P) (D : (P × ℂ) →L[ℝ] ℂ) :
    parameterDbarOperator v D = (1/2 : ℂ) * (D (v,0) + Complex.I * D (Complex.I • v,0)) := by
  change ((1/2 : ℝ) : ℂ) * (D (v,0) + Complex.I * D (Complex.I • v,0)) = _
  norm_num

/-- The actual total derivative vanishes outside the same compact
spatial support, on an open parameter region. No derivative-support premise. -/
theorem jointDerivative_support (a : P → ℂ → ℂ) {S : Set P} {K : Set ℂ}
    (hS : IsOpen S) (hK : IsCompact K)
    (hSupport : ∀ p z, p ∈ S → z ∉ K → a p z = 0) (p : P) (hp : p ∈ S)
    (z : ℂ) (hz : z ∉ K) : fderiv ℝ (Function.uncurry a) (p,z) = 0 := by
  apply (hasFDerivAt_zero_of_eventually_const (0 : ℂ) ?_).fderiv
  have hnP := hS.mem_nhds hp
  have hnZ := hK.isClosed.isOpen_compl.mem_nhds hz
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hnP hnZ] with q hq
  exact hSupport q.1 q.2 hq.1 hq.2

/-- Genuine integrability of the continuous-linear-map-valued joint
derivative convolution. -/
theorem jointDerivative_convolution_integrable (a : P → ℂ → ℂ) {S : Set P} {K : Set ℂ}
    (hS : IsOpen S) (hK : IsCompact K)
    (hSupport : ∀ p z, p ∈ S → z ∉ K → a p z = 0)
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (S ×ˢ univ))
    (p : P) (hp : p ∈ S) (z : ℂ) :
    Integrable (fun w : ℂ => (complexMul (cauchyKernel w)).comp
      (fderiv ℝ (Function.uncurry a) (p,z-w))) volume := by
  have hdc : HasCompactSupport (fun y : ℂ => fderiv ℝ (Function.uncurry a) (p,y)) :=
    HasCompactSupport.intro hK (fun y hy => jointDerivative_support a hS hK hSupport p hp y hy)
  have hd : Continuous (fun y : ℂ => fderiv ℝ (Function.uncurry a) (p,y)) := by
    have hj := (ha.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_fderiv_of_isOpen
      (hS.prod isOpen_univ) le_rfl
    exact hj.comp_continuous (continuous_const.prodMk continuous_id) (fun y => ⟨hp,mem_univ y⟩)
  exact hdc.convolutionExists_right (complexMul.precompR (P × ℂ)) kernel_locallyIntegrable hd z

/-- True complex parameter bar-partial coefficient commutes with the
actual Cauchy transform. All smoothness, common-support and actual integral
conditions are explicit original data hypotheses, not a solver witness. -/
theorem transform_parameter_dbar_transfer (a : P → ℂ → ℂ) {S : Set P} {K : Set ℂ}
    (hS : IsOpen S) (hK : IsCompact K)
    (hSupport : ∀ p z, p ∈ S → z ∉ K → a p z = 0)
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (S ×ˢ univ))
    (v p : P) (hp : p ∈ S) (z : ℂ) :
    parameterDbar (fun p => cauchyTransform (a p)) v p z =
      cauchyTransform (fun y => parameterDbar a v p y) z := by
  have hh := MeasureTheory.hasFDerivAt_convolution_right_with_param complexMul hS hK hSupport
    kernel_locallyIntegrable (ha.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) (p,z) hp
  have hD : fderiv ℝ (Function.uncurry (fun p => cauchyTransform (a p))) (p,z) =
      (cauchyKernel ⋆[complexMul.precompR (P × ℂ),volume]
        (fun y : ℂ => fderiv ℝ (Function.uncurry a) (p,y))) z := hh.fderiv
  unfold parameterDbar
  rw [hD]
  change parameterDbarOperator v
      (∫ w : ℂ, (complexMul (cauchyKernel w)).comp
        (fderiv ℝ (Function.uncurry a) (p,z-w))) =
    ∫ w : ℂ, cauchyKernel w * parameterDbarOperator v
        (fderiv ℝ (Function.uncurry a) (p,z-w))
  rw [← (parameterDbarOperator v).integral_comp_comm
    (jointDerivative_convolution_integrable a hS hK hSupport ha p hp z)]
  apply integral_congr_ae
  filter_upwards with w
  rw [parameterDbarOperator_apply,parameterDbarOperator_apply]
  change (1/2 : ℂ) *
    (cauchyKernel w * (fderiv ℝ (Function.uncurry a) (p,z-w) (v,0)) +
      Complex.I * (cauchyKernel w * (fderiv ℝ (Function.uncurry a) (p,z-w) (Complex.I • v,0)))) =
    cauchyKernel w * ((1/2 : ℂ) *
      (fderiv ℝ (Function.uncurry a) (p,z-w) (v,0) +
        Complex.I * fderiv ℝ (Function.uncurry a) (p,z-w) (Complex.I • v,0)))
  ring

/-- Actual vanishing of all untouched complex parameter bar-partial
coefficients is preserved, rather than merely joint real smoothness. -/
theorem transform_preserves_parameter_dbar_zero (a : P → ℂ → ℂ) {S : Set P} {K : Set ℂ}
    (hS : IsOpen S) (hK : IsCompact K)
    (hSupport : ∀ p z, p ∈ S → z ∉ K → a p z = 0)
    (ha : ContDiffOn ℝ ∞ (Function.uncurry a) (S ×ˢ univ))
    (v p : P) (hp : p ∈ S) (hZero : ∀ y, parameterDbar a v p y = 0) (z : ℂ) :
    parameterDbar (fun p => cauchyTransform (a p)) v p z = 0 := by
  rw [transform_parameter_dbar_transfer a hS hK hSupport ha v p hp z]
  change (∫ w : ℂ, cauchyKernel w * parameterDbar a v p (z-w)) = 0
  simp only [hZero,mul_zero,integral_zero]

#print axioms jointDerivative_support
#print axioms jointDerivative_convolution_integrable
#print axioms transform_parameter_dbar_transfer
#print axioms transform_preserves_parameter_dbar_zero
end CannasHarness.Smooth.Ch16CauchyParameterDerivatives
