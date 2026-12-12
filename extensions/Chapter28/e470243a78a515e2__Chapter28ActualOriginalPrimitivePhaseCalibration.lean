import CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
import CannasHarness.Chapter28ActualFullPhasePeriodReadout

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 13000000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Set Module
namespace CannasHarness.Chapter28ActualOriginalPrimitivePhaseCalibration
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualMarkedStabilizerDiskFromLinearSlice
open CannasHarness.Chapter28ActualOriginalIntegralSliceCharacterBasis
open CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer
open CannasHarness.Chapter28ActualPrimitiveCircleAmbientJet
open CannasHarness.Chapter28ActualFullPhasePeriodReadout

variable {I J K N:Type} [Fintype I] [Fintype K] [DecidableEq I] [Fintype N]

/-- Rotate the actual primitive weight coordinates back into the
original marked subgroup, then into the unchanged ambient period
lattice. No complementary columns are changed or required. -/
def actualOriginalPrimitiveAmbientIntegral
    (C:Basis (I⊕J) ℤ (N→ℤ)) (T:(I→ℤ)≃ₗ[ℤ](K→ℤ)) : (K→ℤ)→ₗ[ℤ](N→ℤ) :=
  (actualMarkedAmbientCocharacter C).comp T.symm.toLinearMap

def actualOriginalPrimitiveAmbientReal
    (C:Basis (I⊕J) ℤ (N→ℤ)) (T:(I→ℝ)≃ₗ[ℝ](K→ℝ)) : (K→ℝ)→ₗ[ℝ](N→ℝ) :=
  (actualIntegralCoordinateRealExtension (actualMarkedAmbientCocharacter C)).comp T.symm.toLinearMap

variable {H:Subgroup (N→Circle)} {χ:H≃*(I→Circle)}
  {φ:K→H→ₜ*Circle} {A:Matrix K I ℤ}

omit [Fintype N] in
theorem actualOriginalPrimitiveAmbientIntegral_unit
    (C:Basis (I⊕J) ℤ (N→ℤ)) (L:ActualIntegralSliceCharacterBasis χ φ A) (k:K) :
    actualOriginalPrimitiveAmbientIntegral C L.lattice (Pi.basisFun ℤ K k)=
      actualMarkedAmbientCocharacter C (L.primitive k) := by
  change actualMarkedAmbientCocharacter C (L.lattice.symm (Pi.basisFun ℤ K k))=_
  have h (i:K) : (L.lattice (L.primitive k)) i=Pi.basisFun ℤ K k i := by
    rw [L.lattice_literal]
    change (∑ j:I,A i j*L.primitive k j)=_
    rw [←L.weight_literal]
    exact L.dual_exact i k
  exact congrArg (actualMarkedAmbientCocharacter C) (L.lattice.symm_apply_eq.mpr (funext h).symm)

omit [Fintype N] in
theorem actualOriginalPrimitiveAmbientReal_integral
    (C:Basis (I⊕J) ℤ (N→ℤ)) (L:ActualIntegralSliceCharacterBasis χ φ A) (z:K→ℤ) :
    actualOriginalPrimitiveAmbientReal C L.realEquiv (realIntegerLatticePoint z)=
      realIntegerLatticePoint (actualOriginalPrimitiveAmbientIntegral C L.lattice z) := by
  change actualIntegralCoordinateRealExtension (actualMarkedAmbientCocharacter C)
    (L.realEquiv.symm (realIntegerLatticePoint z))=_
  rw [L.real_inverse,actualIntegralCoordinateRealExtension_cast,actualIntegralCoordinateRealExtension_cast]
  rfl

omit [Fintype N] in
theorem actualOriginalPrimitiveAmbientReal_unit
    (C:Basis (I⊕J) ℤ (N→ℤ)) (L:ActualIntegralSliceCharacterBasis χ φ A) (k:K) :
    actualOriginalPrimitiveAmbientReal C L.realEquiv (Pi.basisFun ℝ K k)=
      realIntegerLatticePoint (actualMarkedAmbientCocharacter C (L.primitive k)) := by
  rw [←actualIntegralUnitBasis_realification,actualOriginalPrimitiveAmbientReal_integral,
    actualOriginalPrimitiveAmbientIntegral_unit]

/-- Exact full coordinate calibration of the actual original group,
not just the periods of the separate weight lines. -/
theorem actualOriginalPrimitiveAmbientReal_calibration
    (C:Basis (I⊕J) ℤ (N→ℤ)) (L:ActualIntegralSliceCharacterBasis χ φ A)
    (hMark:∀c:I→Circle,(χ.symm c).val=actualMarkedActiveDiskMonomial C c) :
    ActualFullPhaseCalibration H L.fullPhase.toMulEquiv (actualOriginalPrimitiveAmbientReal C L.realEquiv) := by
  intro y
  let x := L.realEquiv.symm y
  change (L.fullPhase.symm (actualTorusPeriodization y)).val=
    actualTorusPeriodization ((actualIntegralCoordinateRealExtension (actualMarkedAmbientCocharacter C)) x)
  have h : L.fullPhase.symm (actualTorusPeriodization y)=χ.symm (actualTorusPeriodization x) := by
    apply χ.injective
    rw [L.period_inverse,χ.apply_symm_apply]
  rw [h,hMark,actualMarkedAmbient_period]

theorem actualOriginalPrimitiveAmbientReal_range
    (C:Basis (I⊕J) ℤ (N→ℤ)) (L:ActualIntegralSliceCharacterBasis χ φ A)
    (hMark:∀c:I→Circle,(χ.symm c).val=actualMarkedActiveDiskMonomial C c) :
    (actualOriginalPrimitiveAmbientReal C L.realEquiv).range=fullRealLineSpace (actualTorusClosedLift H) :=
  actualFullPhase_range_eq_wholeLine H L.fullPhase.toMulEquiv _ (actualOriginalPrimitiveAmbientReal_calibration C L hMark)

#print axioms actualOriginalPrimitiveAmbientIntegral_unit
#print axioms actualOriginalPrimitiveAmbientReal_integral
#print axioms actualOriginalPrimitiveAmbientReal_calibration
#print axioms actualOriginalPrimitiveAmbientReal_range
end CannasHarness.Chapter28ActualOriginalPrimitivePhaseCalibration
