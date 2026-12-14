import CannasHarness.Chapter25ActualHopfNativeCapConnection

set_option autoImplicit false
set_option warningAsError true
noncomputable section
namespace CannasHarness.Chapter25ActualHopfNativeCapConnectionRaw
open Set Function Complex ComplexConjugate
open scoped ContDiff Manifold
open CannasHarness.Smooth.Ch11ActualS3Stereo
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePrincipalTransitions
open CannasHarness.Chapter25ActualHopfNativeCapConnection
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Chapter29LiteralBookRoundSphereNorthChart (bookRoundSphereDenominator)

attribute [local instance] hopfS3ChartedSpace hopfS3_real_isManifold
  bookRoundSphereChartedSpace bookRoundSphere_real_isManifold actualHopfRadianGroupChartedSpace
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IR" => 𝓘(ℝ,ℝ)

theorem rawOriginalCapSmoothEvaluation (i : Fin 2) :
    ContMDiff (ModelWithCorners.tangent IB) IR ∞
      (fun p : TangentBundle IB (hopfCapOpen i) => actualHopfCapPotential i p.1 p.2) :=
  actualHopfCapPotential_eval_contMDiff i

theorem rawOriginalCapStereographicSign (i : Fin 2) (b : hopfCapOpen i) (v : TangentSpace IB b) :
    actualHopfCapPotential i b v =
      - (conj (actualCapStereo i b.val) *
        (show ℂ from mfderiv IB IB (fun x : hopfCapOpen i => actualCapStereo i x.val) b v)).im /
        bookRoundSphereDenominator (actualCapStereo i b.val) :=
  actualHopfCapPotential_stereo i b v

theorem rawOriginalCapGaugeSign (i j : Fin 2) (b : actualHopfNativeCapOverlap i j) (v : TangentSpace IB b) :
    actualHopfCapPotential i (actualHopfOverlapLeft i j b)
        (mfderiv IB IB (actualHopfOverlapLeft i j) b v) -
      actualHopfCapPotential j (actualHopfOverlapRight i j b)
        (mfderiv IB IB (actualHopfOverlapRight i j) b v) =
    actualHopfRadianAngular (actualHopfOverlapRadianPhase i j b)
      (mfderiv IB IR (actualHopfOverlapRadianPhase i j) b v) :=
  actualHopfCapPotential_overlap i j b v

#print axioms rawOriginalCapSmoothEvaluation
#print axioms rawOriginalCapStereographicSign
#print axioms rawOriginalCapGaugeSign
end CannasHarness.Chapter25ActualHopfNativeCapConnectionRaw
