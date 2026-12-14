import CannasHarness.Chapter25ActualHopfNativeCapPhase

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  hopfUnitPhaseChartedSpace

theorem rawActualBothCapNormalizedPhases (i : Fin 2) :
    ContMDiff 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,ℝ) ∞
      (fun z : hopfCapTotalOpen i => capUnitPhase i z) :=
  actualCapUnitPhase_contMDiff i

theorem rawActualForwardHopfProducts (i : Fin 2) :
    ContMDiff (M' := ↥(hopfCapOpen i) × UnitPhase)
      𝓘(ℝ,Fin 3 → ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ)) ∞
      (fun z : hopfCapTotalOpen i => actualCapTrivialization i z) :=
  actualCapTrivialization_forward_contMDiff i

#print axioms rawActualBothCapNormalizedPhases
#print axioms rawActualForwardHopfProducts
