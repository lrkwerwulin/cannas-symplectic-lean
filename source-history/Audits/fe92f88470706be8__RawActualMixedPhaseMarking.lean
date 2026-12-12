import CannasHarness.Chapter28ActualOriginalPhaseFromMixedNativeGerm
import CannasHarness.Chapter29ActualCanonicalMixedIntegerPhase
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 3500000
noncomputable section
open scoped BigOperators
namespace RawActualMixedPhaseMarking
open CannasHarness.Chapter28ActualRelativeMixedIntegerMarking
open CannasHarness.Chapter28ActualMixedModelMomentOrbitCoordinates

/-- Genuine inverse free phase times square of the collapsed phase,
with the coefficient order fixed as free then active. -/
theorem raw_signed_phase_nontrivial (a : StockMixedGroup (Fin 1) (Fin 1)) :
    actualMixedIntegerMarking (fun i (_ : Fin 1)↦
      Sum.elim (fun _ : Fin 1↦(-1:ℤ)) (fun _ : Fin 1↦(2:ℤ)) i) a 0 =
      (a.1 0)⁻¹*(a.2 0)^2 := by
  simp [actualMixedIntegerMarking,Fintype.prod_sum_type,zpow_ofNat]

end RawActualMixedPhaseMarking

#print axioms CannasHarness.Chapter28ActualRelativeMixedIntegerMarking.actualMixedIntegerMarking
#print axioms CannasHarness.Chapter28ActualRelativeMixedIntegerMarking.actualMixedIntegerMarking_contDiffOn
#print axioms CannasHarness.Chapter28ActualOriginalPhaseFromMixedNativeGerm.exists_actualOriginalRelativeLocalPhase_of_mixedNativeGerm
#print axioms CannasHarness.Chapter29ActualCanonicalMixedIntegerPhase.actualCanonicalMixedResidualIntegerMatrix
#print axioms CannasHarness.Chapter29ActualCanonicalMixedIntegerPhase.actualCanonicalMixedResidualIntegerMatrix_marking
#print axioms RawActualMixedPhaseMarking.raw_signed_phase_nontrivial
