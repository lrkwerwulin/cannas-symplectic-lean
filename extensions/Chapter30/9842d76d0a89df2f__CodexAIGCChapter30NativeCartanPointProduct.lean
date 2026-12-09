import CannasHarness.CodexAIGCChapter30NativeCartanPointCohomology

/-! The actual polynomial grading and cup multiplication on point
Cartan cohomology. Finite homogeneous decomposition recovers every
element of the literal polynomial algebra. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
noncomputable section

open Set Polynomial
open scoped BigOperators Polynomial

namespace CannasHarness.Smooth.Ch30CartanPoint

def pointCartanPolynomialEmbedding (n : ℕ) : PointCartanH n →ₗ[ℂ] Polynomial ℂ :=
  (pointCartanWeight n).subtype.comp (pointCartanHEquivWeight n).toLinearMap

theorem pointCartanPolynomialEmbedding_injective (n : ℕ) :
    Function.Injective (pointCartanPolynomialEmbedding n) :=
  Subtype.val_injective.comp (pointCartanHEquivWeight n).injective

/-- Cup multiplication on homogeneous classes is the polynomial
multiplication transported through the actual cycles quotient.
There is no ambiguity from boundaries, since they vanish. -/
def pointCartanCup (n m : ℕ) (a : PointCartanH n) (b : PointCartanH m) :
    PointCartanH (n+m) :=
  (pointCartanHEquivWeight (n+m)).symm
    ⟨pointCartanPolynomialEmbedding n a * pointCartanPolynomialEmbedding m b,
      pointCartanWeight_mul n m _ _ (pointCartanHEquivWeight n a).property
        (pointCartanHEquivWeight m b).property⟩

theorem pointCartanCup_toPolynomial (n m : ℕ) (a : PointCartanH n) (b : PointCartanH m) :
    pointCartanPolynomialEmbedding (n+m) (pointCartanCup n m a b) =
      pointCartanPolynomialEmbedding n a * pointCartanPolynomialEmbedding m b := by
  unfold pointCartanCup
  change ((pointCartanHEquivWeight (n+m))
    ((pointCartanHEquivWeight (n+m)).symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]

def pointCartanMonomialClass (m : ℕ) (c : ℂ) : PointCartanH (2*m) :=
  (pointCartanHEquivWeight (2*m)).symm (⟨Polynomial.monomial m c,pointCartanWeight_monomial m c⟩)

theorem pointCartanMonomialClass_toPolynomial (m : ℕ) (c : ℂ) :
    pointCartanPolynomialEmbedding (2*m) (pointCartanMonomialClass m c) = Polynomial.monomial m c := by
  unfold pointCartanMonomialClass
  change ((pointCartanHEquivWeight (2*m)) ((pointCartanHEquivWeight (2*m)).symm _)).val = _
  rw [LinearEquiv.apply_symm_apply]

theorem pointCartanMonomialClass_product (m n : ℕ) (c d : ℂ) :
    pointCartanPolynomialEmbedding (2*m+2*n)
      (pointCartanCup (2*m) (2*n) (pointCartanMonomialClass m c) (pointCartanMonomialClass n d)) =
    pointCartanPolynomialEmbedding (2*(m+n)) (pointCartanMonomialClass (m+n) (c*d)) := by
  rw [pointCartanCup_toPolynomial,pointCartanMonomialClass_toPolynomial,
    pointCartanMonomialClass_toPolynomial,pointCartanMonomialClass_toPolynomial,
    Polynomial.monomial_mul_monomial]

theorem pointCartanDegreeTwo_generator :
    pointCartanPolynomialEmbedding 2 (pointCartanMonomialClass 1 1) = Polynomial.X := by
  exact (pointCartanMonomialClass_toPolynomial 1 1).trans Polynomial.monomial_one_one_eq_X

theorem pointCartanPolynomial_decomposes (p : Polynomial ℂ) :
    (∑ k ∈ p.support, pointCartanPolynomialEmbedding (2*k)
      (pointCartanMonomialClass k (p.coeff k))) = p := by
  simp only [pointCartanMonomialClass_toPolynomial]
  exact Polynomial.sum_monomial_eq p

end CannasHarness.Smooth.Ch30CartanPoint
