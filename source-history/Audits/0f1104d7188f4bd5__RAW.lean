import CannasHarness.Chapter17ActualHopfPeriodScalarTraceBridge

/-! Test the compatible trace against the exact original native mesh,
and discharge the clock chart's actual exterior condition without
requesting a scalar input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

noncomputable section
open scoped Manifold ContDiff Topology

namespace RawHopfPeriodTrace
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

def originalSlot (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (p u v : HopfClockPlane) : ℝ :=
  Ω (hopfClockSheet s hs p)
    (mfderiv (𝓘(ℝ,HopfClockPlane)) hopfRealProductModel (hopfClockSheet s hs) p u)
    (mfderiv (𝓘(ℝ,HopfClockPlane)) hopfRealProductModel (hopfClockSheet s hs) p v)

theorem whole_actual_corrected_chart_exterior_without_a_supplied_scalar
    (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hk : HopfNativeFiberSkew Ω)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ (A : HopfActualZeroSlicePrimitive Ω) (f : S3 → ℝ),
      ∀ (s : ℝ) (hs : s^2=1) (p u v : HopfClockPlane),
        let clockOne := hopfClockCorrectedOne (hopfClockPullback Ω s hs)
          (actualS3NativeCovectorPullback A.α s hs) (fun y => f (actualStereoFrom s hs y))
        fderiv ℝ clockOne p u v - fderiv ℝ clockOne p v u = originalSlot Ω s hs p u v := by
  obtain ⟨A,f,_,_,hchart⟩ := hopfActual_has_compatible_corrected_chart_inputs Ω hN hS hk hcN hcS
  refine ⟨A,f,?_⟩
  intro s hs p u v
  have h := congrArg (fun W : HopfClockPlane → HopfClockBilinear => W p u v) (hchart s hs)
  change hopfClockSignedExteriorOne
      (hopfClockCorrectedOne (hopfClockPullback Ω s hs) (actualS3NativeCovectorPullback A.α s hs)
        (hopfClockScalarTrace f s hs)) p u v = hopfClockPullback Ω s hs p u v at h
  rw [hopfClockSignedExteriorOne_slots,hopfClockPullback_slots,
    show hopfClockScalarTrace f s hs = (fun y => f (actualStereoFrom s hs y)) from rfl] at h
  exact h

#print axioms whole_actual_corrected_chart_exterior_without_a_supplied_scalar
end RawHopfPeriodTrace
