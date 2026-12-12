import CannasHarness.Chapter16PolarCompactFTC
import CannasHarness.Chapter16CauchyTransformSmooth

/-! The actual one-variable Cauchy fundamental-solution identity,
proved by polar change of variables and genuine radial/angular FTC. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
noncomputable section
open Set Filter MeasureTheory Metric
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch16CauchyFundamental
open Ch16CauchyKernel Ch16PolarWirtinger Ch16PolarCompactFTC

private theorem polarPoint_continuous :
    Continuous (fun p : ℝ × ℝ => polarPoint p.1 p.2) :=
  (Complex.ofRealCLM.continuous.comp continuous_fst).mul
    ((continuous_circleMap 0 1).comp continuous_snd)

/-- Fubini integrability is proved from actual compact support of the
data derivative; angular boundedness alone would not suffice on the half-line. -/
theorem polarDerivative_integrable (a : ℂ → ℂ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) (v : ℝ → ℂ) (hv : Continuous v) :
    IntegrableOn (fun p : ℝ × ℝ => fderiv ℝ a (polarPoint p.1 p.2) (v p.2))
      (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) volume := by
  have hf := (contDiff_infty.mp ha 1).continuous_fderiv one_ne_zero
  have hF : Continuous (fun p : ℝ × ℝ =>
      fderiv ℝ a (polarPoint p.1 p.2) (v p.2)) :=
    (hf.comp polarPoint_continuous).clm_apply (hv.comp continuous_snd)
  obtain ⟨R,hR⟩ := (hc.fderiv ℝ).isBounded.subset_closedBall (0 : ℂ)
  have hK := hF.continuousOn.integrableOn_compact (μ := volume)
    ((isCompact_Icc : IsCompact (Icc (0 : ℝ) R)).prod
      (isCompact_Icc : IsCompact (Icc (-Real.pi) Real.pi)))
  apply hK.of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo)
  intro p hp
  have hpR : R < p.1 := by
    by_contra hn
    exact hp.2 ⟨⟨hp.1.1.le,le_of_not_gt hn⟩,⟨hp.1.2.1.le,hp.1.2.2.le⟩⟩
  have h0 : fderiv ℝ a (polarPoint p.1 p.2) = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    intro hs
    have hb := hR hs
    rw [mem_closedBall,dist_zero_right,polarPoint_norm,abs_of_pos hp.1.1] at hb
    exact (not_le_of_gt hpR) hb
  rw [h0]
  rfl

private theorem integral_radial_product (a : ℂ → ℂ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) :
    (∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
      radialDerivative a p.1 p.2) = -(2 * (Real.pi : ℂ)) * a 0 := by
  have hi := polarDerivative_integrable a hc ha unitCircle (continuous_circleMap 0 1)
  rw [Measure.volume_eq_prod] at hi ⊢
  rw [← setIntegral_prod_swap (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi)
    (fun p : ℝ × ℝ => radialDerivative a p.1 p.2)]
  have hs : IntegrableOn (fun p : ℝ × ℝ => radialDerivative a p.swap.1 p.swap.2)
      (Ioo (-Real.pi) Real.pi ×ˢ Ioi 0) (volume.prod volume) := hi.swap
  rw [setIntegral_prod _ hs]
  change (∫ t : ℝ in Ioo (-Real.pi) Real.pi, ∫ r : ℝ in Ioi 0,
    radialDerivative a r t) = _
  simp_rw [integral_radial_eq a hc ha]
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
    (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos]),intervalIntegral.integral_const]
  change (Real.pi - -Real.pi) • (-a 0) = _
  rw [Complex.real_smul]
  push_cast
  ring

private theorem integral_angular_product (a : ℂ → ℂ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) :
    (∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
      angularCoefficient a p.1 p.2) = 0 := by
  have hi := polarDerivative_integrable a hc ha (fun t => unitCircle t * Complex.I)
    ((continuous_circleMap 0 1).mul_const Complex.I)
  rw [Measure.volume_eq_prod] at hi ⊢
  change IntegrableOn (fun p : ℝ × ℝ => angularCoefficient a p.1 p.2)
    (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) (volume.prod volume) at hi
  rw [setIntegral_prod _ hi]
  apply integral_eq_zero_of_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le
    (show -Real.pi ≤ Real.pi by linarith [Real.pi_pos])]
  exact integral_angular_zero a ha (ne_of_gt hr)

/-- The singular test integral actually exists in native Lebesgue
integration; the result is not an identity between fallback integrals. -/
theorem fundamental_test_integrable (a : ℂ → ℂ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) :
    Integrable (fun z : ℂ => cauchyKernel z * dbarScalar a z) volume := by
  have hs : HasCompactSupport (dbarScalar a) :=
    (hc.fderiv ℝ).comp_left dbarDerivative.map_zero
  have hd : Continuous (dbarScalar a) :=
    dbarDerivative.continuous.comp ((contDiff_infty.mp ha 1).continuous_fderiv one_ne_zero)
  exact kernel_locallyIntegrable.integrable_smul_right_of_hasCompactSupport hd hs

/-- True Lebesgue singular test-function identity with exact 1/pi
normalization. The delta mass is supplied by radial FTC at zero. -/
theorem fundamental_test_identity (a : ℂ → ℂ) (hc : HasCompactSupport a)
    (ha : ContDiff ℝ ∞ a) :
    -(∫ z : ℂ, cauchyKernel z * dbarScalar a z) = a 0 := by
  rw [← Complex.integral_comp_polarCoord_symm,polarCoord_target]
  have he : (∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
      p.1 • (cauchyKernel (Complex.polarCoord.symm p) *
        dbarScalar a (Complex.polarCoord.symm p))) =
      ∫ p : ℝ × ℝ in Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi,
        (1/(2*(Real.pi : ℂ))) * (radialDerivative a p.1 p.2 +
          Complex.I * angularCoefficient a p.1 p.2) := by
    apply setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo)
    intro p hp
    have hpole : Complex.polarCoord.symm p = polarPoint p.1 p.2 := by
      simp [Complex.polarCoord_symm_apply,polarPoint,unitCircle,circleMap,Complex.exp_ofReal_mul_I]
    dsimp only
    rw [hpole]
    exact kernel_polar_identity (fderiv ℝ a (polarPoint p.1 p.2)) (ne_of_gt hp.1) p.2
  rw [he,integral_const_mul]
  have hA := polarDerivative_integrable a hc ha unitCircle (continuous_circleMap 0 1)
  have hB := polarDerivative_integrable a hc ha (fun t => unitCircle t * Complex.I)
    ((continuous_circleMap 0 1).mul_const Complex.I)
  change IntegrableOn (fun p : ℝ × ℝ => radialDerivative a p.1 p.2)
    (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) volume at hA
  change IntegrableOn (fun p : ℝ × ℝ => angularCoefficient a p.1 p.2)
    (Ioi 0 ×ˢ Ioo (-Real.pi) Real.pi) volume at hB
  rw [integral_add hA (hB.const_mul Complex.I),integral_const_mul,
    integral_radial_product a hc ha,integral_angular_product a hc ha]
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  ring

#print axioms polarDerivative_integrable
#print axioms fundamental_test_integrable
#print axioms fundamental_test_identity
end CannasHarness.Smooth.Ch16CauchyFundamental
