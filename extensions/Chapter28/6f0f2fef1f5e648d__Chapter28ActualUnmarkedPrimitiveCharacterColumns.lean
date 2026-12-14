import CannasHarness.Chapter28ActualOriginalUnmarkedStabilizerPeriodLattice

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 10500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
namespace CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualUnmarkedFullLineRealPhase
open CannasHarness.Chapter28ActualUnmarkedSaturatedCharacterLattice
open CannasHarness.Chapter28ActualOriginalUnmarkedStabilizerPeriodLattice
open CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer
open CannasHarness.Chapter28ActualIntegerPhaseFiniteFibers

variable {N K : Type} [Fintype N] [Fintype K]
variable {H : Subgroup (N → Circle)} {φ : K → H →ₜ* Circle}

/-- Basis C⁻¹e_j of the literal intrinsic lattice, with no
choice of a complementary ambient integer basis. -/
def actualUnmarkedPrimitiveCharacterBasis
    (P : ActualUnmarkedCharacterPeriodLattice H φ) :
    Basis K ℤ (actualUnmarkedSaturatedLattice H) :=
  (Pi.basisFun ℤ K).map P.integralCoordinates.symm

/-- Ambient integer columns of the actual intrinsic basis. -/
def actualUnmarkedPrimitiveCharacterColumn
    (P : ActualUnmarkedCharacterPeriodLattice H φ) (j : K) : N → ℤ :=
  (actualUnmarkedPrimitiveCharacterBasis P j).val

theorem actualUnmarkedPrimitiveCharacterBasis_eval
    (P : ActualUnmarkedCharacterPeriodLattice H φ) (j : K) :
    actualUnmarkedPrimitiveCharacterBasis P j = P.integralCoordinates.symm (Pi.basisFun ℤ K j) := by
  rw [actualUnmarkedPrimitiveCharacterBasis,Basis.map_apply]

theorem actualUnmarkedPrimitiveCharacterColumn_mem
    (P : ActualUnmarkedCharacterPeriodLattice H φ) (j : K) :
    actualUnmarkedPrimitiveCharacterColumn P j ∈ actualUnmarkedSaturatedLattice H :=
  (actualUnmarkedPrimitiveCharacterBasis P j).property

theorem actualUnmarkedPrimitiveCharacterColumn_nonzero
    (P : ActualUnmarkedCharacterPeriodLattice H φ) (j : K) :
    actualUnmarkedPrimitiveCharacterColumn P j ≠ 0 := by
  intro hz
  exact (actualUnmarkedPrimitiveCharacterBasis P).ne_zero j (Subtype.ext hz)

/-- Every actual dual column is primitive in the actual AMBIENT
integer lattice. A nonzero dividing integer first forces its vector
into Λ by saturation; the coordinate j then forces it to be a unit. -/
theorem actualUnmarkedPrimitiveCharacterColumn_isUnit_of_dvd
    (P : ActualUnmarkedCharacterPeriodLattice H φ) (j : K)
    (m : ℤ) (z : N → ℤ) (h : m • z = actualUnmarkedPrimitiveCharacterColumn P j) :
    IsUnit m := by
  classical
  have hm : m ≠ 0 := by
    intro hn
    rw [hn,zero_smul] at h
    exact actualUnmarkedPrimitiveCharacterColumn_nonzero P j h.symm
  have hL : z ∈ actualUnmarkedSaturatedLattice H :=
    actualUnmarkedSaturatedLattice_is_saturated H z m hm
      (h.symm ▸ actualUnmarkedPrimitiveCharacterColumn_mem P j)
  let w : actualUnmarkedSaturatedLattice H := ⟨z,hL⟩
  have hV : m • w = actualUnmarkedPrimitiveCharacterBasis P j := Subtype.ext h
  have hC : P.integralCoordinates (m • w) =
      P.integralCoordinates (actualUnmarkedPrimitiveCharacterBasis P j) :=
    congrArg P.integralCoordinates hV
  rw [map_smul,actualUnmarkedPrimitiveCharacterBasis_eval,P.integralCoordinates.apply_symm_apply] at hC
  have he := congrFun hC j
  have hUnit : m * P.integralCoordinates w j = 1 := by
    simpa only [Pi.smul_apply,zsmul_eq_mul,Int.cast_id,Pi.basisFun_apply,Pi.single_eq_same] using he
  exact isUnit_iff_dvd_one.mpr ⟨P.integralCoordinates w j,hUnit.symm⟩

/-- Commutativity of the exact real and integer inverse coordinates
makes the real array of the primitive columns exactly the original
real inverse, not a real lift only modulo periods. -/
theorem actualUnmarkedPrimitiveCharacterColumn_realMap
    (P : ActualUnmarkedCharacterPeriodLattice H φ) :
    actualIntegerArrayRealMap (actualUnmarkedPrimitiveCharacterColumn P) =
      (ActualUnmarkedFullLine H).subtype.comp P.realCoordinates.symm.toLinearMap := by
  classical
  apply (Pi.basisFun ℝ K).ext
  intro j
  have hCol : realIntegerLatticePoint (actualUnmarkedPrimitiveCharacterColumn P j) =
      (P.realCoordinates.symm (Pi.basisFun ℝ K j)).val := by
    have hh := congrArg Subtype.val (P.integral_inverse (Pi.basisFun ℤ K j))
    rw [actualIntegralUnitBasis_realification] at hh
    rw [actualUnmarkedPrimitiveCharacterColumn,actualUnmarkedPrimitiveCharacterBasis_eval]
    exact hh
  rw [actualIntegerArrayRealMap,Pi.basisFun_apply,Fintype.linearCombination_apply_single,one_smul]
  rw [hCol,Pi.basisFun_apply]
  rfl

#print axioms actualUnmarkedPrimitiveCharacterBasis_eval
#print axioms actualUnmarkedPrimitiveCharacterColumn_mem
#print axioms actualUnmarkedPrimitiveCharacterColumn_nonzero
#print axioms actualUnmarkedPrimitiveCharacterColumn_isUnit_of_dvd
#print axioms actualUnmarkedPrimitiveCharacterColumn_realMap
end CannasHarness.Chapter28ActualUnmarkedPrimitiveCharacterColumns
