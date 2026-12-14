import CannasHarness.Chapter25ActualHopfNativeCapPhase
import CannasHarness.Chapter25ActualHopfEquatorialTransition

/-! The original south-to-north Hopf transition is genuinely smooth on
its entire actual open overlap, with the same complex phase already
computed from the original cap sections. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1600000
noncomputable section

namespace CannasHarness.Chapter25ActualHopfNativeCapTransition
open scoped ContDiff Manifold
open CannasHarness.Chapter25ActualHopfRoundProjection
open CannasHarness.Chapter25ActualHopfCapTrivializations
open CannasHarness.Chapter25ActualHopfEquatorialTransition
open CannasHarness.Chapter25ActualHopfNativeRoundMap
open CannasHarness.Chapter25ActualHopfNativeCaps
open CannasHarness.Chapter25ActualHopfNativeCapPhase
open CannasHarness.Chapter29LiteralBookRoundSphereNativeAtlas
open CannasHarness.Smooth.Ch11ActualS3Stereo

attribute [local instance] hopfS3ChartedSpace bookRoundSphereChartedSpace
  hopfUnitPhaseChartedSpace
local notation "IB" => 𝓘(ℝ,ℂ)
local notation "IT" => 𝓘(ℝ,X3)
local notation "IP" => 𝓘(ℝ,ℝ)

def actualHopfOverlapOpen : TopologicalSpace.Opens HopfS2 :=
  ⟨overlap, (actualCaps_open 0).inter (actualCaps_open 1)⟩

theorem actualSouthSectionInNorth_contMDiff :
    ContMDiff (M' := ↥(hopfCapTotalOpen 0)) IB IT ∞
      (fun b : actualHopfOverlapOpen => southSectionInNorth b) := by
  rw [← ContMDiff.subtypeVal_comp_iff (U := hopfCapTotalOpen 0)]
  have hs : actualHopfOverlapOpen ≤ hopfCapOpen 1 :=
    fun _ h => h.2
  have hinc : ContMDiff (M' := ↥(hopfCapOpen 1)) IB IB ∞
      (fun b : actualHopfOverlapOpen => southBase b) :=
    contMDiff_inclusion hs
  exact (actualCapSection_contMDiff 1).comp hinc

theorem actualHopfOverlapTransition_contMDiff :
    ContMDiff IB IP ∞ (fun b : actualHopfOverlapOpen => transition b) :=
  (actualCapUnitPhase_contMDiff 0).comp actualSouthSectionInNorth_contMDiff

/-- The map into the genuine native phase circle is the already computed
south-to-north normalized complex value, with no global angle chosen. -/
theorem actualHopfOverlapTransition_smooth_literal :
    ContMDiff IB IP ∞ (fun b : actualHopfOverlapOpen => transition b) ∧
      ∀ b : actualHopfOverlapOpen,
        (transition b).val = baseComplex b.val / (‖baseComplex b.val‖ : ℂ) :=
  ⟨actualHopfOverlapTransition_contMDiff, actual_overlap_transition_phase⟩

#print axioms actualSouthSectionInNorth_contMDiff
#print axioms actualHopfOverlapTransition_contMDiff
#print axioms actualHopfOverlapTransition_smooth_literal
end CannasHarness.Chapter25ActualHopfNativeCapTransition
