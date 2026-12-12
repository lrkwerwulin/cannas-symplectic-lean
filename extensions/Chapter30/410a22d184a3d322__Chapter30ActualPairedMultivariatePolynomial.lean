import CannasHarness.Chapter30ActualPairedVolumeDeterminant
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing

/-! The signed normalized top symplectic coefficient of the true
finite-vector affine coupling is a multivariate polynomial. This
uses the original pairing alternation, not a determinant square
root asserted polynomial. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
noncomputable section
open scoped BigOperators
namespace CannasHarness.Smooth.Ch30BookCircle

variable {I V : Type*} [Fintype I] [AddCommGroup V] [Module ℝ V] {n : ℕ}

def bookVectorAffineBilin (B : LinearMap.BilinForm ℝ V)
    (C : I→LinearMap.BilinForm ℝ V) (x : I→ℝ) : LinearMap.BilinForm ℝ V :=
  B-∑ i, x i • C i

def bookVectorAffineBilinEntry (B : LinearMap.BilinForm ℝ V)
    (C : I→LinearMap.BilinForm ℝ V) (u v : V) : MvPolynomial I ℝ :=
  MvPolynomial.C (B u v)-∑ i, MvPolynomial.C (C i u v)*MvPolynomial.X i

def bookPairedVectorAffinePolynomial (B : LinearMap.BilinForm ℝ V)
    (C : I→LinearMap.BilinForm ℝ V) (b : PairIndex n→V) : MvPolynomial I ℝ :=
  ∑ σ : Equiv.Perm (PairIndex n), MvPolynomial.C ((σ.sign:ℤ):ℝ) *
    ∏ j, bookVectorAffineBilinEntry B C (b (σ (j,false))) (b (σ (j,true)))

def bookNormalizedPairedVectorPolynomial (B : LinearMap.BilinForm ℝ V)
    (C : I→LinearMap.BilinForm ℝ V) (b : PairIndex n→V) : MvPolynomial I ℝ :=
  MvPolynomial.C (bookPairReferenceConstant n)⁻¹ * bookPairedVectorAffinePolynomial B C b

theorem book_vector_affine_bilin_entry_eval
    (B : LinearMap.BilinForm ℝ V) (C : I→LinearMap.BilinForm ℝ V) (x : I→ℝ) (u v : V) :
    MvPolynomial.eval x (bookVectorAffineBilinEntry B C u v)=bookVectorAffineBilin B C x u v := by
  simp only [bookVectorAffineBilinEntry,bookVectorAffineBilin,map_sub,map_sum,map_mul,
    MvPolynomial.eval_C,MvPolynomial.eval_X,LinearMap.sub_apply,LinearMap.sum_apply,
    LinearMap.smul_apply,smul_eq_mul,mul_comm (x _)]

theorem book_paired_vector_affine_eval
    (B : LinearMap.BilinForm ℝ V) (C : I→LinearMap.BilinForm ℝ V)
    (b : PairIndex n→V) (x : I→ℝ) :
    MvPolynomial.eval x (bookPairedVectorAffinePolynomial B C b)=
      bookPairedAlternating (bookVectorAffineBilin B C x) b := by
  rw [book_paired_alternating_apply]
  simp only [bookPairedVectorAffinePolynomial,map_sum,map_mul,map_prod,MvPolynomial.eval_C,
    book_vector_affine_bilin_entry_eval]

theorem book_normalized_paired_vector_eval
    (B : LinearMap.BilinForm ℝ V) (C : I→LinearMap.BilinForm ℝ V)
    (b : PairIndex n→V) (x : I→ℝ) :
    MvPolynomial.eval x (bookNormalizedPairedVectorPolynomial B C b)=
      bookNormalizedPairedVolume (bookVectorAffineBilin B C x) b := by
  rw [bookNormalizedPairedVectorPolynomial,map_mul,MvPolynomial.eval_C,book_paired_vector_affine_eval,
    bookNormalizedPairedVolume,div_eq_mul_inv,mul_comm]

theorem book_vector_affine_bilin_entry_degree
    (B : LinearMap.BilinForm ℝ V) (C : I→LinearMap.BilinForm ℝ V) (u v : V) :
    (bookVectorAffineBilinEntry B C u v).totalDegree ≤ 1 := by
  unfold bookVectorAffineBilinEntry
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) ?_)
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  exact (MvPolynomial.totalDegree_mul _ _).trans (by simp)

theorem book_paired_vector_affine_degree
    (B : LinearMap.BilinForm ℝ V) (C : I→LinearMap.BilinForm ℝ V) (b : PairIndex n→V) :
    (bookPairedVectorAffinePolynomial B C b).totalDegree ≤ n := by
  unfold bookPairedVectorAffinePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro σ _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C,zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n,(1:ℕ) := Finset.sum_le_sum (fun i _ => book_vector_affine_bilin_entry_degree B C _ _)
    _=n := by simp

theorem book_normalized_paired_vector_degree
    (B : LinearMap.BilinForm ℝ V) (C : I→LinearMap.BilinForm ℝ V) (b : PairIndex n→V) :
    (bookNormalizedPairedVectorPolynomial B C b).totalDegree ≤ n := by
  unfold bookNormalizedPairedVectorPolynomial
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C,zero_add]
  exact book_paired_vector_affine_degree B C b

#print axioms book_normalized_paired_vector_eval
#print axioms book_normalized_paired_vector_degree
end CannasHarness.Smooth.Ch30BookCircle
