import CannasHarness.Chapter25ActualHopfNativeCapCurvature

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeCapCurvatureRaw
open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativePrincipalTransitions
open CannasHarness.Chapter25ActualHopfNativeCapConnection
open CannasHarness.Chapter25ActualHopfNativeCapCurvature
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart (bookRoundSphereDenominator)
attribute [local instance] bookRoundSphereChartedSpace bookRoundSphere_real_isManifold
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "O" => actualHopfNativeCapOverlap 0 1

theorem rawOriginalSignedChartCurvature (w u v : ℂ) :
    fderiv ℝ (fun y : ℂ => actualHopfStereoPotential y v) w u -
      fderiv ℝ (fun y : ℂ => actualHopfStereoPotential y u) w v =
        -2 * (conj u * v).im / (bookRoundSphereDenominator w)^2 :=
  actualHopfStereoExterior_formula w u v

theorem rawOriginalStereoCurvatureSameNativeOverlap (b : O) (u v : TangentSpace IB b) :
    actualHopfStereoCurvature (actualSouthStereoOnOverlap b)
      (mfderiv IB IB actualSouthStereoOnOverlap b u)
      (mfderiv IB IB actualSouthStereoOnOverlap b v) =
    actualHopfStereoCurvature (actualNorthStereoOnOverlap b)
      (mfderiv IB IB actualNorthStereoOnOverlap b u)
      (mfderiv IB IB actualNorthStereoOnOverlap b v) :=
  actualHopfOverlapStereo_curvature_bilinear b u v

theorem rawOriginalStereoCurvatureSmoothAndAlternating :
    ContDiff ℝ ∞ (fun p : ℂ × (ℂ × ℂ) => actualHopfStereoCurvature p.1 p.2.1 p.2.2) ∧
      ∀ w u : ℂ, actualHopfStereoCurvature w u u = 0 :=
  ⟨actualHopfStereoCurvature_eval_contDiff,actualHopfStereoCurvature_alt⟩

#print axioms rawOriginalSignedChartCurvature
#print axioms rawOriginalStereoCurvatureSameNativeOverlap
#print axioms rawOriginalStereoCurvatureSmoothAndAlternating
end CannasHarness.Chapter25ActualHopfNativeCapCurvatureRaw
