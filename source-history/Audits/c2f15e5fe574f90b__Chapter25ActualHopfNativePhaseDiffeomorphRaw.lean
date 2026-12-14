import CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter24WeightedSupportCircle (RadianGroup)
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeRadianAction
open CannasHarness.Chapter25ActualHopfNativePhaseDiffeomorph

attribute [local instance] actualHopfRadianGroupChartedSpace hopfUnitPhaseChartedSpace

theorem rawActualOriginalRadianPhaseDiffeomorphism :
    ∃ d : Diffeomorph 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ) RadianGroup UnitPhase ∞,
      (∀ g, d g = actualHopfRadianUnitPhase g) ∧
      (∀ g h, (d (g*h)).val = (d g).val * (d h).val) :=
  ⟨actualHopfRadianPhaseDiffeomorph, fun _ => rfl, actualHopfRadianPhaseDiffeomorph_mul⟩

theorem rawActualOriginalRadianMultiplication :
    ContMDiff (ModelWithCorners.prod 𝓘(ℝ,ℝ) 𝓘(ℝ,ℝ)) 𝓘(ℝ,ℝ) ∞
      (fun x : RadianGroup × RadianGroup => x.1*x.2) :=
  actualHopfRadianGroup_mul_contMDiff

#print axioms rawActualOriginalRadianPhaseDiffeomorphism
#print axioms rawActualOriginalRadianMultiplication
