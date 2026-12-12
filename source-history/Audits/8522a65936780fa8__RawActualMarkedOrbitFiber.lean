import CannasHarness.Chapter28ActualMarkedLeftCoframeNaturality
import CannasHarness.Chapter28ActualMarkedQuadraticJet
set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Set Module
namespace RawActualMarkedOrbitFiber
open CannasHarness.Chapter28ActualMarkedAnnihilatorCoordinates
open CannasHarness.Chapter28ActualMarkedFreeMomentumShift
open CannasHarness.Chapter28ActualMarkedQuadraticJet

abbrev Ix := Fin 1⊕Fin 1
abbrev E := Ix→ℝ

def rawFrame : Basis Ix ℝ E := Pi.basisFun ℝ Ix
def rawK : Submodule ℝ E := actualMarkedLeftPeriodSpan rawFrame
def rawKvec : rawK :=
  ⟨rawFrame (Sum.inl 0),Submodule.subset_span ⟨(0 : Fin 1),rfl⟩⟩

def rawEll : actualMarkedContinuousAnnihilator rawK :=
  (actualMarkedAnnihilatorCoordinates rawFrame rawK rfl).symm (fun _↦3)

/-- A genuinely nonzero annihilating covector kills the actual left
period and has the prescribed value on the complementary period. -/
theorem raw_annihilator_actual_two_block_values :
    rawEll.val (rawFrame (Sum.inl 0))=0 ∧ rawEll.val (rawFrame (Sum.inr 0))=3 :=
  ⟨actualMarkedAnnihilatorCoordinates_inverse_active rawFrame rawK rfl (fun _↦3) 0,
   actualMarkedAnnihilatorCoordinates_inverse_free rawFrame rawK rfl (fun _↦3) 0⟩

def rawP : E→L[ℝ]rawK :=
  (ContinuousLinearMap.toSpanSingleton ℝ rawKvec).comp
    ((ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Ix↦ℝ) (Sum.inl 0))+
     (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : Ix↦ℝ) (Sum.inr 0)))

def rawA (x : rawK) : ℝ→L[ℝ]ℝ := x.val (Sum.inl 0) • ContinuousLinearMap.id ℝ ℝ

theorem rawP_right_nonzero_value : rawP (rawFrame (Sum.inr 0))=rawKvec := by
  change ((rawFrame (Sum.inr 0) (Sum.inl 0))+(rawFrame (Sum.inr 0) (Sum.inr 0)))•rawKvec=rawKvec
  simp [rawFrame,Pi.basisFun_apply]

/-- Analytic nonzero calibration (not a claim of a one-dimensional
symplectic slice): a complementary direction is NOT killed by the
kernel projection, so its quadratic momentum correction is 2 and
its actual derivative on the unit direction is also 2. -/
theorem raw_nonzero_complement_correction :
    actualMarkedFreeQuadratic rawFrame rawK rawP rawA (ContinuousLinearMap.mul ℝ ℝ) 0 2 (0 : Fin 1)=2 ∧
      actualMarkedQuadraticJet rawFrame rawK rawP rawA (ContinuousLinearMap.mul ℝ ℝ) 2 1 (0 : Fin 1)=2 := by
  constructor
  · unfold actualMarkedFreeQuadratic
    rw [rawP_right_nonzero_value]
    norm_num [rawA,rawKvec,rawFrame,Pi.basisFun_apply]
  · rw [actualMarkedQuadraticJet_eval,rawP_right_nonzero_value]
    norm_num [rawA,rawKvec,rawFrame,Pi.basisFun_apply]

end RawActualMarkedOrbitFiber

#print axioms CannasHarness.Chapter28ActualMarkedLeftCoframeNaturality.actualMarkedLeftCoframe_natural
#print axioms CannasHarness.Chapter28ActualMarkedAnnihilatorCoordinates.actualMarkedAnnihilatorCoordinates
#print axioms CannasHarness.Chapter28ActualMarkedAnnihilatorCoordinates.actualMarkedAnnihilatorCoordinates_inverse_active
#print axioms CannasHarness.Chapter28ActualMarkedAnnihilatorCoordinates.actualMarkedAnnihilatorCoordinates_inverse_free
#print axioms CannasHarness.Chapter28ActualMarkedFreeMomentumShift.actualMarkedFreeMomentumShift
#print axioms CannasHarness.Chapter28ActualMarkedFreeMomentumShift.actualMarkedFreeMomentumShift_moment
#print axioms CannasHarness.Chapter28ActualMarkedFreeMomentumShift.actualMarkedFreeMomentumShift_ann_active
#print axioms CannasHarness.Chapter28ActualMarkedQuadraticJet.actualMarkedQuadraticJet_eval
#print axioms CannasHarness.Chapter28ActualMarkedQuadraticJet.actualMarkedFreeQuadratic_hasFDerivAt
#print axioms CannasHarness.Chapter28ActualMarkedQuadraticJet.actualMarkedFreeMomentumShift_hasFDerivAt
#print axioms RawActualMarkedOrbitFiber.raw_annihilator_actual_two_block_values
#print axioms RawActualMarkedOrbitFiber.raw_nonzero_complement_correction
