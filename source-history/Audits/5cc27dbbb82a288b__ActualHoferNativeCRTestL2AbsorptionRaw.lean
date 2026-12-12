import CannasHarness.Chapter11HoferNativeActualReflectedCRTestCutoff

/-! Independent literal coordinate statement on the actual product
Lebesgue rectangle. The coefficient is only assumed continuous on
the closed rectangle and close to the actual standard quarter turn. -/
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 14000000
noncomputable section
open Set MeasureTheory
open scoped ContDiff
namespace ActualHoferNativeCRTestL2AbsorptionRaw
open CannasHarness.Smooth.Ch11HoferEnergy
open CannasHarness.Smooth.Ch11HoferNativeBoundary
local notation "P" => CylinderModel
local notation "W" => P×P

theorem smooth_compact_interior_actual_four_scalar_L2_estimate
    (f : P→W) (J : P→W→L[ℝ]W) (a b c d : ℝ) (hab : a≤b) (hcd : c≤d)
    (hf : ContDiff ℝ ∞ f) (hSupp : tsupport f⊆(Ioo a b×ˢIoo c d))
    (hJ : ContinuousOn J (Icc a b×ˢIcc c d))
    (hNear : ∀ z∈Icc a b×ˢIcc c d,‖J z-nativeHoferBoundaryStandardJ‖≤(1/4:ℝ)) :
    (∫ z in (Ioc a b×ˢIoc c d),
      let s := fderiv ℝ f z domainS
      let t := fderiv ℝ f z domainT
      (s.1.1^2+s.1.2^2+s.2.1^2+s.2.2^2)+(t.1.1^2+t.1.2^2+t.2.1^2+t.2.2^2)
      ∂((volume : Measure ℝ).prod volume))≤
      4*(∫ z in (Ioc a b×ˢIoc c d),
        let e := fderiv ℝ f z domainT-J z (fderiv ℝ f z domainS)
        e.1.1^2+e.1.2^2+e.2.1^2+e.2.2^2 ∂((volume : Measure ℝ).prod volume)) := by
  change nativeHoferCRRectIntegral a b c d (nativeHoferCRTestGradientSquare f)≤
    4*nativeHoferCRRectIntegral a b c d (nativeHoferCRTestResidualSquare J f)
  exact actual_native_hofer_CR_rectangle_L2_perturbation_absorption J f a b c d hab hcd hf
    (native_hofer_CR_interior_test_support f a b c d hSupp).2 hJ hNear

#check actual_native_hofer_reflected_coefficient_near_axis_test_L2
#print axioms smooth_compact_interior_actual_four_scalar_L2_estimate
end ActualHoferNativeCRTestL2AbsorptionRaw
