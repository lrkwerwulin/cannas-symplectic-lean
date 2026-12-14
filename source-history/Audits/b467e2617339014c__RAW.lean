import CannasHarness.Chapter17ActualHopfMixedPeriodNativePotential

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1200000

noncomputable section
open Function
open scoped ContDiff Manifold
namespace Audit.OriginalCannasHopfMixedPeriodNativePotential
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo (X3 S3 actualStereo)
open CannasHarness.Smooth.Ch11ActualS3NativeTangent
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

theorem rawTrueS3PotentialForHopfMixedPeriod (Ω : HopfProductNativeBilinearField)
    (H : HopfClockClosedActualData Ω) :
    ∃ f : ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) → ℝ,
      ContMDiff (𝓘(ℝ,X3)) (𝓘(ℝ,ℝ)) ∞ f ∧
      ∀ (p : S3) (v : TangentSpace (𝓘(ℝ,X3)) p),
        (mfderiv (𝓘(ℝ,X3)) (𝓘(ℝ,ℝ)) f p v : ℝ) =
          (hopfActualMixedPeriodNativeOneForm Ω H).1 p v := by
  obtain ⟨f,hf,h⟩ := hopfActualMixedPeriodNativeOneForm_has_scalar_potential Ω H
  exact ⟨f,hf,fun p v => congrArg (fun A : NativeCotangentField => A p v) h⟩

theorem rawSamePotentialInBothLiteralHopfPeriodCharts (Ω : HopfProductNativeBilinearField)
    (H : HopfClockClosedActualData Ω) :
    ∃ f : S3 → ℝ,
      ContMDiff (𝓘(ℝ,X3)) (𝓘(ℝ,ℝ)) ∞ f ∧
      ∀ (s : ℝ) (hs : s^2=1), fderiv ℝ (f ∘ ((actualStereo s hs).symm : X3 → S3)) =
        hopfMixedPeriod (hopfClockPullback Ω s hs) := by
  obtain ⟨f,hf,h⟩ := hopfActualMixedPeriodNativeOneForm_has_scalar_potential Ω H
  refine ⟨f,hf,?_⟩
  intro s hs
  rw [← actual_s3_native_real_differential_in_true_stereo hf s hs,h]
  exact hopfActualMixedPeriodNativeOneForm_chart Ω H s hs

#print axioms rawTrueS3PotentialForHopfMixedPeriod
#print axioms rawSamePotentialInBothLiteralHopfPeriodCharts
end Audit.OriginalCannasHopfMixedPeriodNativePotential

