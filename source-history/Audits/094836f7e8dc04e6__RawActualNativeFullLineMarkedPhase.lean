import CannasHarness.Chapter28ActualNativeFullLineMarkedPhase
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 2500000
noncomputable section
open Set Module Topology
namespace RawActualNativeFullLineMarkedPhase
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualNativeFullLineMarkedPhase

theorem raw_actual_full_stock_circle_line_rank :
    finrank ℝ (fullRealLineSpace (actualTorusClosedLift (⊤ : Subgroup (Fin 1→Circle))))=1 := by
  have h : fullRealLineSpace (actualTorusClosedLift (⊤ : Subgroup (Fin 1→Circle)))=⊤ := by
    ext x
    rw [mem_fullRealLineSpace]
    constructor
    · intro _
      exact Submodule.mem_top
    · intro _ t
      change actualTorusPeriodization (t•x)∈(⊤ : Subgroup (Fin 1→Circle))
      exact Subgroup.mem_top _
  rw [h,finrank_top]
  simp

end RawActualNativeFullLineMarkedPhase
#print axioms CannasHarness.Chapter28ActualNativeFullLineMarkedPhase.exists_actualFullLineMarkedPhase
#print axioms CannasHarness.Chapter28ActualNativeFullLineMarkedPhase.actualNativeFullLinePhaseInclusion_injective
#print axioms CannasHarness.Chapter28ActualNativeFullLineMarkedPhase.actualNativeFullLinePhaseInclusion_continuous
#print axioms RawActualNativeFullLineMarkedPhase.raw_actual_full_stock_circle_line_rank
