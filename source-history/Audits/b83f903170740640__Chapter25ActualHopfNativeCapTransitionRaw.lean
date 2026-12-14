import CannasHarness.Chapter25ActualHopfNativeCapTransition

set_option autoImplicit false
set_option warningAsError true
noncomputable section
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfEquatorialTransition
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter25ActualHopfNativeCapTransition
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas

attribute [local instance] bookRoundSphereChartedSpace hopfUnitPhaseChartedSpace

theorem rawActualEntireHopfCapOverlapSmoothNormalizedPhase :
    ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,ℝ) ∞ (fun b : actualHopfOverlapOpen => transition b) ∧
      ∀ b : actualHopfOverlapOpen,
        (transition b).val = baseComplex b.val / (‖baseComplex b.val‖ : ℂ) :=
  actualHopfOverlapTransition_smooth_literal

#print axioms rawActualEntireHopfCapOverlapSmoothNormalizedPhase
