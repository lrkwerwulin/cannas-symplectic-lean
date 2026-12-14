import CannasHarness.Chapter25ActualHopfNativeFibreDivision

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativeFibreDivision
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] actualHopfRadianGroupChartedSpace hopfS3ChartedSpace
  bookRoundSphereChartedSpace hopfUnitPhaseChartedSpace

theorem rawActualSameHopfFibreDivisionIsSmoothAndUnique :
    ContMDiffOn (ModelWithCorners.prod 𝓘(ℝ,Fin 3 → ℝ) 𝓘(ℝ,Fin 3 → ℝ)) 𝓘(ℝ,ℝ) ∞
      actualHopfDivision {p : HopfS3 × HopfS3 | actualHopfRound p.1 = actualHopfRound p.2} ∧
    (∀ (z w : HopfS3), actualHopfRound z = actualHopfRound w →
      rotate (actualHopfDivision (z,w)) z = w ∧
        ∀ g : RadianGroup, rotate g z = w → g = actualHopfDivision (z,w)) :=
  ⟨actualHopfDivision_contMDiffOn_sameFibre, fun z w h =>
    actualHopfDivision_sends_and_unique (z,w) h⟩

theorem rawActualDivisionAgreesWithEitherCap (i : Fin 2) (z w : HopfS3)
    (h : actualHopfRound z = actualHopfRound w) (hz : actualHopfRound z ∈ cap i) :
    (actualHopfRadianUnitPhase (actualHopfDivision (z,w))).val =
      (actualCapDiffeomorph i ⟨w,show actualHopfRound w ∈ cap i from h ▸ hz⟩).2.val /
        (actualCapDiffeomorph i ⟨z,hz⟩).2.val :=
  actualHopfDivision_eq_cap_ratio i z w h hz

theorem rawActualHopfDivisionPhaseHasOneGlobalFormula (z w : HopfS3)
    (h : actualHopfRound z = actualHopfRound w) :
    (actualHopfRadianUnitPhase (actualHopfDivision (z,w))).val =
      star (z.val 0) * w.val 0 + star (z.val 1) * w.val 1 :=
  actualHopfDivision_phase_eq_fibreScalar (z,w) h

#print axioms rawActualHopfDivisionPhaseHasOneGlobalFormula
#print axioms rawActualSameHopfFibreDivisionIsSmoothAndUnique
#print axioms rawActualDivisionAgreesWithEitherCap
