import CannasHarness.Chapter28ActualStockMonomialComposition

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 8500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function Module
open scoped BigOperators
namespace CannasHarness.Chapter28ActualStockRelativeIntegralTransition
open CannasHarness.Smooth.Ch27IntegerSubtorus
open CannasHarness.Chapter28ActualStockMonomialComposition

variable {I J K E : Type} [Fintype I] [Fintype J] [Fintype K] [AddCommGroup E]

/-- The *actual* native relative phase map between two independently
chosen complete lattice bases. Using integer coefficients, not a
real logarithm, is what makes this global on the stock circles. -/
def actualStockRelativeMark (B : Basis I ℤ E) (C : Basis J ℤ E) : (I→Circle)→*(J→Circle) :=
  integerTorusHom (fun j i↦C.repr (B i) j)

omit [Fintype I] [Fintype K] in
theorem actualStockRelativeMark_column_calibration
    (A : Basis I ℤ E) (B : Basis J ℤ E) (L : E→ₗ[ℤ]ℤ) (i:I) :
    L (A i)=∑j:J,L (B j)*B.repr (A i) j := by
  have h := congrArg L (B.sum_repr (A i)).symm
  simp only [map_sum,map_smul,smul_eq_mul] at h
  exact h.trans (Finset.sum_congr rfl (fun _ _↦mul_comm _ _))

/-- Relative changes of actual integer stock marks compose on the
true product tori, even when all three bases have different index
types. -/
theorem actualStockRelativeMark_comp
    (A : Basis I ℤ E) (B : Basis J ℤ E) (C : Basis K ℤ E) (z:I→Circle) :
    actualStockRelativeMark B C (actualStockRelativeMark A B z)=actualStockRelativeMark A C z := by
  apply actualStockMonomial_comp_apply
  intro k i
  exact actualStockRelativeMark_column_calibration A B (C.coord k) i

omit [Fintype J] [Fintype K] in
theorem actualStockRelativeMark_self (A : Basis I ℤ E) (z:I→Circle) :
    actualStockRelativeMark A A z=z := by
  classical
  have h : (fun i j:I↦A.repr (A j) i)=(fun i j:I↦if i=j then (1:ℤ) else 0) := by
    funext i j
    by_cases h:i=j
    · subst j; simp
    · simp [h]
  change integerTorusHom (fun i j:I↦A.repr (A j) i) z=z
  rw [h,actualStockMonomial_identity]

omit [Fintype K] in
theorem actualStockRelativeMark_inverse (A : Basis I ℤ E) (B : Basis J ℤ E) (z:I→Circle) :
    actualStockRelativeMark B A (actualStockRelativeMark A B z)=z :=
  (actualStockRelativeMark_comp A B A z).trans (actualStockRelativeMark_self A z)

omit [Fintype K] in
/-- The actual relative native mark factors the original ambient
integer map over the *same original stock torus*, irrespective of
any active/free split. -/
theorem actualStockRelativeMark_ambient {N:Type} [Fintype N]
    (A : Basis I ℤ (N→ℤ)) (B : Basis J ℤ (N→ℤ)) (z:I→Circle) :
    integerTorusHom (fun n j↦B j n) (actualStockRelativeMark A B z)=
      integerTorusHom (fun n i↦A i n) z := by
  apply actualStockMonomial_comp_apply
  intro n i
  exact actualStockRelativeMark_column_calibration A B (LinearMap.proj n) i

#print axioms actualStockRelativeMark_comp
#print axioms actualStockRelativeMark_inverse
#print axioms actualStockRelativeMark_ambient
end CannasHarness.Chapter28ActualStockRelativeIntegralTransition
