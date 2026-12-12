import CannasHarness.Chapter11HoferNativeReflectedCRDifferenceLocalUniform

/-! Genuine integration by parts for scalar C¹ functions on the
actual two-coordinate rectangle, with only the test vanishing on
its faces. This uses Fubini and the first-order fundamental theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 12400000
noncomputable section
open Set MeasureTheory Filter Function
open scoped ContDiff Topology
namespace CannasHarness.Smooth.Ch11HoferNativeBoundary
open Ch11HoferEnergy
local notation "P" => CylinderModel
local notation "ν" => Measure.prod (volume : Measure ℝ) (volume : Measure ℝ)

theorem native_hofer_CR_C1_rectangle_partial_integral_zero
    (w : P→ℝ) (hw : ContDiff ℝ 1 w) (a b c d : ℝ) (hab : a≤b) (hcd : c≤d)
    (hF : NativeHoferCRTestZeroFaces w a b c d)
    (v : P) (hv : v=domainS∨v=domainT) :
    nativeHoferCRRectIntegral a b c d (fun z=>fderiv ℝ w z v)=0 := by
  let G : P→ℝ := fun z=>fderiv ℝ w z v
  have hG : Continuous G := native_hofer_CR_C1_partial_continuous w hw v
  have hi : IntegrableOn G (Ioc a b×ˢIoc c d) ν :=
    native_hofer_CR_rectangle_integrable a b c d G hG.continuousOn
  change (∫ z in Ioc a b×ˢIoc c d,G z ∂ν)=0
  rw [setIntegral_prod G hi]
  rcases hv with h | h
  · have his : Integrable (Function.uncurry (fun s t=>G (s,t)))
        ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc c d))) := by
      rw [Measure.prod_restrict]
      exact hi
    rw [integral_integral_swap his]
    calc
      _ = ∫ t in Ioc c d,(0:ℝ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [←intervalIntegral.integral_of_le hab]
        have he : (∫ s in a..b,G (s,t))=w (b,t)-w (a,t) := by
          apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          · intro s _hs
            have hg := (hw.differentiable one_ne_zero (s,t)).hasFDerivAt.comp_hasDerivAt s
              ((hasDerivAt_id s).prodMk (hasDerivAt_const s t))
            simpa only [G,h,domainS,Function.comp_def,id_eq] using hg
          · exact (hG.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _
        rw [he,hF.right t (Ioc_subset_Icc_self ht),hF.left t (Ioc_subset_Icc_self ht),sub_zero]
      _ = 0 := integral_zero _ _
  · calc
      _ = ∫ s in Ioc a b,(0:ℝ) := by
        apply integral_congr_ae
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        rw [←intervalIntegral.integral_of_le hcd]
        have he : (∫ t in c..d,G (s,t))=w (s,d)-w (s,c) := by
          apply intervalIntegral.integral_eq_sub_of_hasDerivAt
          · intro t _ht
            have hg := (hw.differentiable one_ne_zero (s,t)).hasFDerivAt.comp_hasDerivAt t
              ((hasDerivAt_const t s).prodMk (hasDerivAt_id t))
            simpa only [G,h,domainT,Function.comp_def] using hg
          · exact (hG.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
        rw [he,hF.upper s (Ioc_subset_Icc_self hs),hF.lower s (Ioc_subset_Icc_self hs),sub_zero]
      _ = 0 := integral_zero _ _

theorem native_hofer_CR_C1_rectangle_integrate_by_parts
    (u φ : P→ℝ) (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ)
    (a b c d : ℝ) (hab : a≤b) (hcd : c≤d) (hSupp : tsupport φ⊆Ioo a b×ˢIoo c d)
    (v : P) (hv : v=domainS∨v=domainT) :
    -(∫ z,u z*fderiv ℝ φ z v ∂nativeHoferCRRectMeasure a b c d)=
      ∫ z,fderiv ℝ u z v*φ z ∂nativeHoferCRRectMeasure a b c d := by
  let w : P→ℝ := fun z=>u z*φ z
  have hw : ContDiff ℝ 1 w := hu.mul hφ
  have hFaces := (native_hofer_CR_interior_test_support φ a b c d hSupp).2
  have hwFaces : NativeHoferCRTestZeroFaces w a b c d :=
    ⟨fun t ht=>by simp only [w,hFaces.left t ht,mul_zero],
     fun t ht=>by simp only [w,hFaces.right t ht,mul_zero],
     fun s hs=>by simp only [w,hFaces.lower s hs,mul_zero],
     fun s hs=>by simp only [w,hFaces.upper s hs,mul_zero]⟩
  have hZero := native_hofer_CR_C1_rectangle_partial_integral_zero w hw a b c d hab hcd hwFaces v hv
  let A : P→ℝ := fun z=>u z*fderiv ℝ φ z v
  let B : P→ℝ := fun z=>fderiv ℝ u z v*φ z
  have hA : Continuous A := hu.continuous.mul (native_hofer_CR_C1_partial_continuous φ hφ v)
  have hB : Continuous B := (native_hofer_CR_C1_partial_continuous u hu v).mul hφ.continuous
  have hEq : (fun z=>fderiv ℝ w z v) = fun z=>A z+B z := by
    funext z
    change fderiv ℝ (fun z=>u z*φ z) z v = _
    rw [fderiv_fun_mul (hu.differentiable one_ne_zero z) (hφ.differentiable one_ne_zero z)]
    simp only [A,B,add_apply,smul_apply,smul_eq_mul]
    ring
  rw [hEq,nativeHoferCRRectIntegral,
    integral_add (native_hofer_CR_rectangle_integrable a b c d A hA.continuousOn)
      (native_hofer_CR_rectangle_integrable a b c d B hB.continuousOn)] at hZero
  change -(∫ z,A z ∂nativeHoferCRRectMeasure a b c d)=∫ z,B z ∂nativeHoferCRRectMeasure a b c d
  linarith
#print axioms native_hofer_CR_C1_rectangle_integrate_by_parts
end CannasHarness.Smooth.Ch11HoferNativeBoundary
