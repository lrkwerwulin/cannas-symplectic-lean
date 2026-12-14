import CannasHarness.Chapter17ActualHopfSignedMixedPeriod

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 980000

noncomputable section
open Filter
open scoped ContDiff Manifold Topology

namespace Audit.OriginalCannasHopfClockMixedPeriod
open CannasHarness.Ch17ActualHopf
open CannasHarness.Smooth.Ch11ActualS3Stereo (X3 S3 actualStereoFrom)
open CannasHarness.Smooth.Ch11ActualRadialMesh (meshAverage)
attribute [local instance] hopfProductCircleCharts hopfProductSphereCharts

theorem rawActualCircleSphereSheet (s : ℝ) (hs : s^2=1) :
    ContMDiff (𝓘(ℝ,ℝ × X3)) hopfRealProductModel ∞
      (fun (p : ℝ × X3) => ((p.1 : AddCircle (1:ℝ)),actualStereoFrom s hs p.2)) :=
  hopfClockSheet_contMDiff s hs

theorem rawActualClockTensor (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (t : ℝ) (x u : X3) :
    hopfClockMixedTensor (hopfClockPullback Ω s hs) (x,t) u =
      Ω ((t : AddCircle (1:ℝ)),actualStereoFrom s hs x)
        (mfderiv (𝓘(ℝ,ℝ × X3)) hopfRealProductModel (hopfClockSheet s hs) (t,x) (1,0))
        (mfderiv (𝓘(ℝ,ℝ × X3)) hopfRealProductModel (hopfClockSheet s hs) (t,x) (0,u)) :=
  rfl

theorem rawActualMixedPeriodSignedEndpoint (F : (ℝ × X3) → HopfClockBilinear)
    (hF : ContDiff ℝ ∞ F)
    (hC : ∀ p a b c : ℝ × X3,
      fderiv ℝ F p a b c - fderiv ℝ F p b a c + fderiv ℝ F p c a b = 0)
    (x u v : X3) :
    fderiv ℝ (hopfMixedPeriod F) x u v - fderiv ℝ (hopfMixedPeriod F) x v u =
      F (1,x) (0,u) (0,v) - F (0,x) (0,u) (0,v) :=
  hopfMixedPeriod_signed_endpoint hF hC x u v

theorem rawActualNativeCircleLoopMixedPeriodClosed
    (Ω : HopfProductNativeBilinearField) (s : ℝ) (hs : s^2=1)
    (hF : ContDiff ℝ ∞ (hopfClockPullback Ω s hs))
    (hC : HopfClockSignedClosed (hopfClockPullback Ω s hs)) (x u v : X3) :
    fderiv ℝ (hopfMixedPeriod (hopfClockPullback Ω s hs)) x u v -
      fderiv ℝ (hopfMixedPeriod (hopfClockPullback Ω s hs)) x v u = 0 :=
  hopfActualMixedPeriod_closed_in_each_stereo Ω s hs hF hC x u v

#print axioms rawActualCircleSphereSheet
#print axioms rawActualClockTensor
#print axioms rawActualMixedPeriodSignedEndpoint
#print axioms rawActualNativeCircleLoopMixedPeriodClosed
end Audit.OriginalCannasHopfClockMixedPeriod

