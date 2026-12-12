import CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Data.Int.Order.Units

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 6500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Function Module BigOperators
namespace CannasHarness.Chapter28ActualWeightDualBasis
open CannasHarness.Smooth.Ch27ClosedLiftLattice
open CannasHarness.Chapter28ActualMarkedLatticeScalarTransfer
open CannasHarness.Chapter28ActualWeightPeriodLatticeEquivalence

variable {I K : Type} [Fintype I] [Fintype K]

omit [Fintype I] [Fintype K] in
def integralCoordinateDualPullback (L : (I→ℤ)≃ₗ[ℤ](K→ℤ)) :
    Dual ℤ (K→ℤ)≃ₗ[ℤ]Dual ℤ (I→ℤ) where
  toFun f := f.comp L.toLinearMap
  invFun g := g.comp L.symm.toLinearMap
  left_inv f := by
    ext v
    exact congrArg f (L.apply_symm_apply v)
  right_inv g := by
    ext v
    exact congrArg g (L.symm_apply_apply v)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype I] in
/-- The genuine weight coordinates, as homomorphisms on the original
cocharacter lattice, are a basis of its integral dual. -/
def actualWeightDualBasis (L : (I→ℤ)≃ₗ[ℤ](K→ℤ)) : Basis K ℤ (Dual ℤ (I→ℤ)) := by
  classical
  exact (Pi.basisFun ℤ K).dualBasis.map (integralCoordinateDualPullback L)

omit [Fintype I] in
theorem actualWeightDualBasis_apply (L : (I→ℤ)≃ₗ[ℤ](K→ℤ)) (k:K) (x:I→ℤ) :
    actualWeightDualBasis L k x=L x k := by
  classical
  rw [actualWeightDualBasis,Basis.map_apply]
  change (Pi.basisFun ℤ K).dualBasis k (L x)=_
  rw [Basis.dualBasis_apply,Pi.basisFun_repr]

omit [Fintype I] in
/-- The original primitive cocharacters dual to these actual characters. -/
def actualWeightPrimitiveBasis (L : (I→ℤ)≃ₗ[ℤ](K→ℤ)) : Basis K ℤ (I→ℤ) :=
  (Pi.basisFun ℤ K).map L.symm

omit [Fintype I] in
theorem actualWeightDualBasis_primitive (L : (I→ℤ)≃ₗ[ℤ](K→ℤ)) (k j:K) :
    actualWeightDualBasis L k (actualWeightPrimitiveBasis L j)=Pi.basisFun ℤ K j k := by
  rw [actualWeightDualBasis_apply,actualWeightPrimitiveBasis,Basis.map_apply,L.apply_symm_apply]

omit [Fintype K] in
/-- Every row index identification gives a determinant of +1 or -1.
There is no choice of preferred orientation or order in the assertion. -/
theorem actualWeightMatrix_reindex_det (A : Matrix K I ℤ)
    (L : (I→ℤ)≃ₗ[ℤ](K→ℤ)) (hL : ∀ u:I→ℤ,L u=A.mulVecLin u) (e : I≃K) [DecidableEq I] :
    (A.submatrix e id).det=1 ∨ (A.submatrix e id).det= -1 := by
  let D := L.trans (LinearEquiv.funCongrLeft ℤ ℤ e)
  have hD : LinearMap.toMatrix (Pi.basisFun ℤ I) (Pi.basisFun ℤ I) D.toLinearMap=A.submatrix e id := by
    ext i j
    rw [LinearMap.toMatrix_apply,Pi.basisFun_repr]
    change L (Pi.basisFun ℤ I j) (e i)=A (e i) j
    rw [hL,actualWeightMatrix_basis_eval]
  have hu := LinearEquiv.isUnit_det D (Pi.basisFun ℤ I) (Pi.basisFun ℤ I)
  rw [hD] at hu
  exact sq_eq_one_iff.mp (Int.isUnit_sq hu)

/-- On the period-one product the faithful, square real and integral readouts
give a topological group isomorphism, not just an isogeny. -/
def actualWeightPhaseIso (A : Matrix K I ℤ)
    (hRank : Fintype.card I=Fintype.card K) (hA : Injective (actualWeightPhaseHom A)) :
    (I→Circle)≃ₜ*(K→Circle) := by
  let E : (I→Circle)≃*(K→Circle) :=
    MulEquiv.ofBijective (actualWeightPhaseHom A) (actualWeightPhaseHom_bijective A hRank hA)
  have h : Continuous (E : (I→Circle)→(K→Circle)) := actualWeightPhaseHom_continuous A
  let Etop := h.homeoOfEquivCompactToT2 (f:=E.toEquiv)
  exact { toMulEquiv := E, continuous_toFun := h, continuous_invFun := Etop.continuous_invFun }

theorem actualWeightPrimitive_real (L : (I→ℤ)≃ₗ[ℤ](K→ℤ))
    (j:K) (t:ℝ) :
    actualIntegralCoordinateRealEquiv L (t • realIntegerLatticePoint (actualWeightPrimitiveBasis L j))=
      t • Pi.basisFun ℝ K j := by
  rw [map_smul,actualIntegralCoordinateRealEquiv_apply,actualIntegralCoordinateRealExtension_cast,
    actualWeightPrimitiveBasis,Basis.map_apply]
  change t • realIntegerLatticePoint (L (L.symm (Pi.basisFun ℤ K j)))=_
  rw [L.apply_symm_apply,actualIntegralUnitBasis_realification]

/-- The signed, already-normalized parameter on a primitive dual cocharacter
is the standard single coordinate for all real t, including negative t. -/
theorem actualWeightPrimitive_period (A : Matrix K I ℤ)
    (hRank : Fintype.card I=Fintype.card K) (hA : Injective (actualWeightPhaseHom A))
    (j:K) (t:ℝ) :
    actualWeightPhaseHom A (actualTorusPeriodization
      (t • realIntegerLatticePoint (actualWeightPrimitiveBasis (actualWeightLatticeEquiv A hRank hA) j)))=
    actualTorusPeriodization (t • Pi.basisFun ℝ K j) := by
  rw [(actualWeightLattice_real_period_both A hRank hA).1,actualWeightPrimitive_real]

#print axioms actualWeightDualBasis
#print axioms actualWeightDualBasis_primitive
#print axioms actualWeightMatrix_reindex_det
#print axioms actualWeightPhaseIso
#print axioms actualWeightPrimitive_period
end CannasHarness.Chapter28ActualWeightDualBasis
