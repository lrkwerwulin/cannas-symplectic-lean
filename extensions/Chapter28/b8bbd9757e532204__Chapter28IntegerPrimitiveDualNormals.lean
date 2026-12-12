import CannasHarness.Chapter28IntegerEdgeRealExtension
import Mathlib.LinearAlgebra.Dual.Basis
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
noncomputable section
open Module
namespace CannasHarness.Chapter28IntegerPrimitiveDualNormals
open CannasHarness.Chapter28IntegerEdgeRealExtension
variable {n : ℕ}
/-- The actual standard integer dot pairing is perfect. This is a
constructed equivalence,not a supplied integral-duality hypothesis. -/
def actualIntegerDotEquiv : IntegerEdgeVector n≃ₗ[ℤ]Module.Dual ℤ (IntegerEdgeVector n) :=
  (Pi.basisFun ℤ (Fin n)).toDualEquiv

theorem actualIntegerDotEquiv_value (a z : IntegerEdgeVector n) :
    actualIntegerDotEquiv a z=∑j : Fin n,a j*z j := by
  conv_lhs => rw [←(Pi.basisFun ℤ (Fin n)).sum_repr z]
  rw [map_sum]
  simp_rw [map_smul]
  simp only [actualIntegerDotEquiv,Basis.toDualEquiv_apply,Basis.toDual_apply_left,
    Pi.basisFun_repr,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro j _
  exact mul_comm _ _

variable (B : Basis (Fin n) ℤ (IntegerEdgeVector n))
/-- Actual signed dual NORMAL lattice basis. It is a Z-basis of the
same original STANDARD lattice,not merely independent covectors. -/
def actualIntegerOutwardBasis : Basis (Fin n) ℤ (IntegerEdgeVector n) :=
  B.dualBasis.map ((actualIntegerDotEquiv (n:=n)).symm.trans (LinearEquiv.neg ℤ))

theorem actualIntegerOutwardBasis_dot (i : Fin n) :
    actualIntegerDotEquiv (actualIntegerOutwardBasis B i)= -B.dualBasis i := by
  change actualIntegerDotEquiv (-((actualIntegerDotEquiv (n:=n)).symm (B.dualBasis i)))= -B.dualBasis i
  rw [map_neg,LinearEquiv.apply_symm_apply]

theorem actualIntegerOutwardBasis_pairing (i j : Fin n) :
    (∑k : Fin n,actualIntegerOutwardBasis B i k*B j k)= -(if j=i then (1 : ℤ) else 0) := by
  have h := congrArg (fun f : Module.Dual ℤ (IntegerEdgeVector n)↦f (B j))
    (actualIntegerOutwardBasis_dot B i)
  rw [actualIntegerDotEquiv_value,LinearMap.neg_apply,Basis.dualBasis_apply_self] at h
  exact h

/-- Explicit original-lattice primitivity criterion:no integer factor
except a unit can divide this actual lattice vector. -/
def IsActualPrimitiveIntegerVector (a : IntegerEdgeVector n) : Prop :=
  ∀(k : ℤ)(z : IntegerEdgeVector n),a=k•z→IsUnit k

/-- Primitivity is PROVED from the literal basis coordinate being1,
not assumed as a new geometric condition. -/
theorem actualIntegerBasis_primitive (C : Basis (Fin n) ℤ (IntegerEdgeVector n)) (i : Fin n) :
    IsActualPrimitiveIntegerVector (C i) := by
  intro k z h
  apply isUnit_iff_dvd_one.mpr
  refine ⟨C.repr z i,?_⟩
  have he := congrArg (fun a : IntegerEdgeVector n↦C.repr a i) h
  simpa only [Basis.repr_self,Finsupp.single_eq_same,map_smul,Finsupp.smul_apply,smul_eq_mul] using he

theorem actualIntegerOutwardBasis_primitive (i : Fin n) :
    IsActualPrimitiveIntegerVector (actualIntegerOutwardBasis B i) :=
  actualIntegerBasis_primitive _ i

/-- Literal continuous REAL dot functional of an actual INTEGER
lattice vector. The vector and ambient pairing are unchanged. -/
def actualIntegerRealDot (a : IntegerEdgeVector n) : RealEdgeVector n→L[ℝ]ℝ :=
  ∑j : Fin n,(a j : ℝ)•(ContinuousLinearMap.proj j : RealEdgeVector n→L[ℝ]ℝ)

theorem actualIntegerRealDot_value (a : IntegerEdgeVector n) (x : RealEdgeVector n) :
    actualIntegerRealDot a x=∑j : Fin n,(a j : ℝ)*x j := by
  simp [actualIntegerRealDot,smul_eq_mul]

theorem actualIntegerOutwardBasis_real_pairing (i j : Fin n) :
    actualIntegerRealDot (actualIntegerOutwardBasis B i) (actualIntegerEdgeRealBasis B j)=
      -(if j=i then (1 : ℝ) else 0) := by
  rw [actualIntegerRealDot_value,actualIntegerEdgeRealBasis_value]
  change (∑k : Fin n,(actualIntegerOutwardBasis B i k : ℝ)*(B j k : ℝ))=_
  exact_mod_cast actualIntegerOutwardBasis_pairing B i j
end CannasHarness.Chapter28IntegerPrimitiveDualNormals
