import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.SmallDegree

/-! A top alternating tensor constructed directly from an
actual two-form with one ordered factor per pair. The scalar
alternation of an affine family is literally a polynomial,
with a proof of its native degree bound. No determinant-square
or positivity assumption is used at this stage. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5500000
noncomputable section
open Function Polynomial
open scoped BigOperators Polynomial
namespace CannasHarness.Smooth.Ch30BookCircle

abbrev PairIndex (n : ℕ) := Fin n × Bool

section Bilinear
variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]

private def pairFactor (B : LinearMap.BilinForm ℝ V) (v : PairIndex n→V) (i : Fin n) : ℝ :=
  B (v (i,false)) (v (i,true))

/-- If only one argument is changed, the one affected pair
factor separates from the product of the unchanged pairs. -/
private theorem paired_update_factor (B : LinearMap.BilinForm ℝ V)
    [DecidableEq (PairIndex n)] (v : PairIndex n→V) (p : PairIndex n) (z : V) :
    (∏ i, pairFactor B (update v p z) i) =
      pairFactor B (update v p z) p.1 * ∏ i ∈ Finset.univ.erase p.1, pairFactor B v i := by
  rw [←Finset.mul_prod_erase Finset.univ (pairFactor B (update v p z)) (Finset.mem_univ p.1)]
  congr 1
  refine Finset.prod_congr rfl (fun i hi => ?_)
  have hn : i≠p.1 := (Finset.mem_erase.mp hi).1
  have h0 : (i,false)≠p := fun h => hn (congrArg Prod.fst h)
  have h1 : (i,true)≠p := fun h => hn (congrArg Prod.fst h)
  simp only [pairFactor,update_of_ne h0,update_of_ne h1]

/-- The unalternated multilinear pairing product. -/
def bookPairedMultilinear (B : LinearMap.BilinForm ℝ V) :
    MultilinearMap ℝ (fun _ : PairIndex n => V) ℝ where
  toFun v := ∏ i, pairFactor B v i
  map_update_add' v p x y := by
    rw [paired_update_factor B v p (x+y),paired_update_factor B v p x,paired_update_factor B v p y]
    rcases p with ⟨i,b⟩
    cases b <;> simp [pairFactor,add_mul]
  map_update_smul' v p a x := by
    rw [paired_update_factor B v p (a•x),paired_update_factor B v p x]
    rcases p with ⟨i,b⟩
    cases b <;> simp [pairFactor,mul_assoc]

/-- Signed alternation of the true paired tensor product. Its
normalization will be set by the standard symplectic pair form,
not by a choice of orientation of the arbitrary ambient space. -/
def bookPairedAlternating (B : LinearMap.BilinForm ℝ V) : V [⋀^PairIndex n]→ₗ[ℝ] ℝ :=
  MultilinearMap.alternatization (bookPairedMultilinear B)

theorem book_paired_alternating_apply (B : LinearMap.BilinForm ℝ V) (v : PairIndex n→V) :
    bookPairedAlternating B v = ∑ σ : Equiv.Perm (PairIndex n),
      ((σ.sign : ℤ) : ℝ) * ∏ i, B (v (σ (i,false))) (v (σ (i,true))) := by
  simp only [bookPairedAlternating, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, bookPairedMultilinear, MultilinearMap.coe_mk,
    pairFactor, Units.smul_def, zsmul_eq_mul]

/-- The actual signed scalar top coefficient of B - tC, as a
univariate polynomial with no analytic witness. -/
def bookPairedAffinePolynomial (B C : LinearMap.BilinForm ℝ V) (v : PairIndex n→V) :
    ℝ[X] := ∑ σ : Equiv.Perm (PairIndex n), Polynomial.C ((σ.sign : ℤ) : ℝ) *
      ∏ i, (Polynomial.C (B (v (σ (i,false))) (v (σ (i,true)))) -
        Polynomial.C (C (v (σ (i,false))) (v (σ (i,true)))) * X)

theorem book_paired_affine_polynomial_eval (B C : LinearMap.BilinForm ℝ V)
    (v : PairIndex n→V) (t : ℝ) :
    (bookPairedAffinePolynomial B C v).eval t = bookPairedAlternating (B-t•C) v := by
  rw [book_paired_alternating_apply]
  unfold bookPairedAffinePolynomial
  simp only [eval_finsetSum, eval_mul, eval_prod, eval_sub, eval_C, eval_X,
    LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, mul_comm t]

theorem book_paired_affine_polynomial_degree (B C : LinearMap.BilinForm ℝ V)
    (v : PairIndex n→V) :
    (bookPairedAffinePolynomial B C v).natDegree ≤ n := by
  unfold bookPairedAffinePolynomial
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun σ _ => ?_)
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (1:ℕ) := by
      refine Finset.sum_le_sum (fun i _ => ?_)
      exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp)
        ((Polynomial.natDegree_C_mul_le _ _).trans (by simp)))
    _ = n := by simp

end Bilinear

#print axioms book_paired_alternating_apply
#print axioms book_paired_affine_polynomial_eval
#print axioms book_paired_affine_polynomial_degree
end CannasHarness.Smooth.Ch30BookCircle
