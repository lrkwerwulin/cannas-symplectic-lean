import CannasHarness.Chapter28IntegerEdgesActualNormalGerms
import Mathlib.Algebra.Group.Subgroup.Ker
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
noncomputable section
open Module Set Topology
namespace CannasHarness.Chapter28StandardLatticeCovectorTransport
open CannasHarness.Chapter28IntegerEdgeRealExtension
open CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28RealEdgeBasisSupports
variable {n : ℕ}

/-- The literal integer inclusion as an actual additive homomorphism. -/
def actualStandardIntegerCastHom : IntegerEdgeVector n→+RealEdgeVector n where
  toFun := actualIntegerVectorCast
  map_zero' := by ext i;simp [actualIntegerVectorCast]
  map_add' := by intro x y;ext i;simp [actualIntegerVectorCast]

theorem actualStandardIntegerCast_injective : Function.Injective (actualStandardIntegerCastHom (n:=n)) := by
  intro x y h
  ext i
  have hi := congr_fun h i
  change (x i : ℝ)=(y i : ℝ) at hi
  exact_mod_cast hi

/-- The SAME standard period lattice,as the actual subgroup of R^n,
not a quotient/lattice supplied as a new geometric input. -/
def actualStandardPeriodLattice : AddSubgroup (RealEdgeVector n) := actualStandardIntegerCastHom.range

def actualStandardPeriodLatticeEquiv : IntegerEdgeVector n≃ₗ[ℤ](actualStandardPeriodLattice (n:=n)) :=
  (AddMonoidHom.ofInjective actualStandardIntegerCast_injective).toIntLinearEquiv

theorem actualStandardPeriodLatticeEquiv_value (z : IntegerEdgeVector n) :
    (actualStandardPeriodLatticeEquiv z).val=actualIntegerVectorCast z := rfl

def actualStandardLatticeBasis (B : Basis (Fin n) ℤ (IntegerEdgeVector n)) :
    Basis (Fin n) ℤ (actualStandardPeriodLattice (n:=n)) :=
  B.map actualStandardPeriodLatticeEquiv

theorem actualStandardLatticeBasis_value (B : Basis (Fin n) ℤ (IntegerEdgeVector n)) (i : Fin n) :
    (actualStandardLatticeBasis B i).val=actualIntegerVectorCast (B i) := rfl

/-- True evaluation coordinates on the ACTUAL continuous dual of R^n,
constructed from a full real basis;no coordinate-map witness input. -/
def actualBasisCovectorCoordinates (R : Basis (Fin n) ℝ (RealEdgeVector n)) :
    ((RealEdgeVector n)→L[ℝ]ℝ)≃L[ℝ]RealEdgeVector n :=
  (LinearMap.toContinuousLinearMap.symm.trans R.dualBasis.equivFun).toContinuousLinearEquiv

theorem actualBasisCovectorCoordinates_value (R : Basis (Fin n) ℝ (RealEdgeVector n))
    (f : RealEdgeVector n→L[ℝ]ℝ) (i : Fin n) : actualBasisCovectorCoordinates R f i=f (R i) := by
  change R.dualBasis.equivFun f.toLinearMap i=f (R i)
  exact R.dualBasis_equivFun _ i

/-- The canonical actual dot identification R^n≃(R^n)*. Its precise
formula is proved below;it is not a silently chosen dual comparison. -/
def actualStandardCovectorDot : RealEdgeVector n≃L[ℝ](RealEdgeVector n→L[ℝ]ℝ) :=
  (actualBasisCovectorCoordinates (Pi.basisFun ℝ (Fin n))).symm

theorem actualStandardCovectorDot_basis (x : RealEdgeVector n) (i : Fin n) :
    actualStandardCovectorDot x ((Pi.basisFun ℝ (Fin n)) i)=x i := by
  rw [←actualBasisCovectorCoordinates_value]
  exact congr_fun ((actualBasisCovectorCoordinates (Pi.basisFun ℝ (Fin n))).apply_symm_apply x) i

theorem actualStandardCovectorDot_value (x y : RealEdgeVector n) :
    actualStandardCovectorDot x y=∑i : Fin n,x i*y i := by
  conv_lhs => rw [←(Pi.basisFun ℝ (Fin n)).sum_repr y]
  rw [map_sum]
  simp_rw [map_smul,actualStandardCovectorDot_basis,Pi.basisFun_repr,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- Canonical covector/lattice pairing is EXACTLY the literal
integer dot functional already used for original finite-V geometry. -/
theorem actualStandardCovectorDot_integer (x : RealEdgeVector n) (z : IntegerEdgeVector n) :
    actualStandardCovectorDot x (actualIntegerVectorCast z)=actualIntegerRealDot z x := by
  rw [actualStandardCovectorDot_value,actualIntegerRealDot_value]
  apply Finset.sum_congr rfl
  intro i _
  exact mul_comm _ _

/-- The actual normal evaluation coordinates on the true original
covector ambient space,using the CONSTRUCTED signed dual Z-basis. -/
def actualOriginalIntegerNormalCoordinates (B : Basis (Fin n) ℤ (IntegerEdgeVector n)) :
    (RealEdgeVector n→L[ℝ]ℝ)≃L[ℝ]RealEdgeVector n :=
  actualBasisCovectorCoordinates (actualIntegerEdgeRealBasis (actualIntegerOutwardBasis B))

theorem actualOriginalIntegerNormalCoordinates_pairing (B : Basis (Fin n) ℤ (IntegerEdgeVector n))
    (i : Fin n) (f : RealEdgeVector n→L[ℝ]ℝ) :
    f (actualStandardLatticeBasis (actualIntegerOutwardBasis B) i).val=
      actualOriginalIntegerNormalCoordinates B f i := by
  rw [actualStandardLatticeBasis_value,actualOriginalIntegerNormalCoordinates,
    actualBasisCovectorCoordinates_value,actualIntegerEdgeRealBasis_value]

/-- Exact original lattice basis/real frame compatibility required
by the native construction,not an assumed real extension. -/
theorem actualStandardPeriodBasis_compatible (i : Fin n) :
    (actualStandardLatticeBasis (Pi.basisFun ℤ (Fin n)) i).val=(Pi.basisFun ℝ (Fin n)) i := by
  ext j
  simp [actualStandardLatticeBasis_value,actualIntegerVectorCast,Pi.basisFun_apply,Pi.single_apply]

/-- Normal coordinates on the actual original covector image carry
exactly the signed integer pairing,including its outward sign. -/
theorem actualOriginalIntegerNormalCoordinates_dot (B : Basis (Fin n) ℤ (IntegerEdgeVector n))
    (x : RealEdgeVector n) (i : Fin n) :
    actualOriginalIntegerNormalCoordinates B (actualStandardCovectorDot x) i=
      actualIntegerRealDot (actualIntegerOutwardBasis B i) x := by
  rw [←actualOriginalIntegerNormalCoordinates_pairing,actualStandardLatticeBasis_value,
    actualStandardCovectorDot_integer]

end CannasHarness.Chapter28StandardLatticeCovectorTransport
