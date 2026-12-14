import CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeCapDiffeomorph
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  hopfUnitPhaseChartedSpace

theorem rawBothOriginalNativeCapDiffeomorphisms (i : Fin 2) :
    ∃ d : Diffeomorph 𝓘(ℝ,Fin 3 → ℝ) (ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ))
        (↥(hopfCapTotalOpen i)) (↥(hopfCapOpen i) × UnitPhase) ∞,
      d.toHomeomorph = actualCapTrivialization i ∧
      (∀ z : hopfCapTotalOpen i, (d z).1.val = actualHopfRound z.val) ∧
      (∀ (b : hopfCapOpen i) (u : UnitPhase) (j : Fin 2),
        (d.symm (b,u)).val.val j = u.val * (actualCapSection i b).val j) :=
  ⟨actualCapDiffeomorph i, actualCapDiffeomorph_toHomeomorph i,
    actualCapDiffeomorph_over_base i, actualCapDiffeomorph_inverse_coordinate i⟩

theorem rawOriginalCapInverseSmooth (i : Fin 2) :
    ContMDiff (M := ↥(hopfCapOpen i) × UnitPhase) (M' := ↥(hopfCapTotalOpen i))
      (ModelWithCorners.prod 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ)) 𝓘(ℝ,Fin 3 → ℝ) ∞
      (fun q => (actualCapTrivialization i).symm q) :=
  actualCapTrivialization_inverse_contMDiff i

#print axioms rawBothOriginalNativeCapDiffeomorphisms
#print axioms rawOriginalCapInverseSmooth
