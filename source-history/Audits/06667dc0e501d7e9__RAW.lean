import CannasHarness.Chapter17ActualHopfPeriodScalarCompatibleCore

/-! Test the compatible trace against the exact original native mesh,
and discharge the clock chart's actual exterior condition without
requesting a scalar input. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1800000

noncomputable section
open Filter
open scoped Manifold ContDiff Topology

namespace RawHopfPeriodTrace
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Smooth.Ch11ActualRadialMesh (meshAverage)
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

def originalSlot (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (p u v : HopfClockPlane) : ℝ :=
  Ω (hopfClockSheet s hs p)
    (mfderiv (𝓘(ℝ,HopfClockPlane)) hopfRealProductModel (hopfClockSheet s hs) p u)
    (mfderiv (𝓘(ℝ,HopfClockPlane)) hopfRealProductModel (hopfClockSheet s hs) p v)

theorem common_actual_sphere_trace_recovers_literal_signed_mesh
    (Ω : HopfProductNativeBilinearField)
    (hN : ContDiff ℝ ∞ (hopfClockPullback Ω 1 actualNorthSign))
    (hS : ContDiff ℝ ∞ (hopfClockPullback Ω (-1) actualSouthSign))
    (hcN : HopfClockSignedClosed (hopfClockPullback Ω 1 actualNorthSign))
    (hcS : HopfClockSignedClosed (hopfClockPullback Ω (-1) actualSouthSign)) :
    ∃ f : S3 → ℝ, ContMDiff (𝓘(ℝ,X3)) (𝓘(ℝ,ℝ)) ∞ f ∧
      ∀ (s : ℝ) (hs : s^2=1) (x u : X3),
        Tendsto (fun n : ℕ => meshAverage
          (fun t => originalSlot Ω s hs (t,x) (1,0) (0,u)) (n+1)) atTop
          (𝓝 (fderiv ℝ (fun y => f (actualStereoFrom s hs y)) x u)) := by
  obtain ⟨f,hf,htrace⟩ := hopfActualPeriod_has_true_scalar_trace_core Ω hN hS hcN hcS
  refine ⟨f,hf,?_⟩
  intro s hs x u
  have hd : fderiv ℝ (fun y => f (actualStereoFrom s hs y)) x =
      hopfMixedPeriod (hopfClockPullback Ω s hs) x := ((htrace s hs).2 x).fderiv
  rw [hd]
  rcases sq_eq_one_iff.mp hs with hm | hm
  · subst s
    exact hopfActualMixedPeriod_tendsto_native_clock_mesh Ω 1 hs hN x u
  · subst s
    exact hopfActualMixedPeriod_tendsto_native_clock_mesh Ω (-1) hs hS x u


#print axioms common_actual_sphere_trace_recovers_literal_signed_mesh
end RawHopfPeriodTrace
