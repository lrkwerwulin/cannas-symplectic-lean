import CannasHarness.Chapter17ActualHopfPeriodScalarCompatibleCore
import CannasHarness.Chapter17ActualHopfCorrectedClockExterior

/-! Connect the literal same-sphere trace to the already checked corrected
clock equations in the compatible degree-two environment. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 2100000

noncomputable section
open scoped Manifold ContDiff

namespace CannasHarness.Ch17ActualHopf
open Smooth.Ch11ActualS3Stereo
open Smooth.Ch11ActualS3NativeTangent
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts
local notation "I₃" => 𝓘(ℝ,X3)
local notation "Iᵣ" => 𝓘(ℝ,ℝ)

/-- Solve the corrected formula's very same explicit trace predicate,
without importing the older historical degree-one facade. -/
theorem hopfActualPeriod_has_compatible_scalar_trace (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ f : S3 → ℝ, ContMDiff I₃ Iᵣ ∞ f ∧ HopfActualPeriodScalarTrace Ω f :=
  hopfActualPeriod_has_true_scalar_trace_core Ω hN hS hcN hcS

theorem hopfActual_has_compatible_corrected_chart_inputs (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hk : HopfNativeFiberSkew Ω)
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ (A : HopfActualZeroSlicePrimitive Ω) (f : S3 → ℝ),
      ContMDiff I₃ Iᵣ ∞ f ∧ HopfActualPeriodScalarTrace Ω f ∧
      ∀ (s : ℝ) (hs : s^2=1),
        hopfClockSignedExteriorOne
          (hopfClockCorrectedOne (hopfClockPullback Ω s hs)
            (actualS3NativeCovectorPullback A.α s hs) (hopfClockScalarTrace f s hs)) =
          hopfClockPullback Ω s hs := by
  obtain ⟨A⟩ := hopfActualZeroSlice_has_native_primitive Ω hN hS hk hcN hcS
  obtain ⟨f,hfs,hf⟩ := hopfActualPeriod_has_compatible_scalar_trace Ω hN hS hcN hcS
  refine ⟨A,f,hfs,hf,?_⟩
  intro s hs
  rcases sq_eq_one_iff.mp hs with hm | hm
  · subst s
    exact hopfActualCorrectedClock_signed_exterior_in_every_actual_chart Ω hk A f hf 1 hs hN hcN
  · subst s
    exact hopfActualCorrectedClock_signed_exterior_in_every_actual_chart Ω hk A f hf (-1) hs hS hcS

#print axioms hopfActualPeriod_has_compatible_scalar_trace
#print axioms hopfActual_has_compatible_corrected_chart_inputs

end CannasHarness.Ch17ActualHopf
