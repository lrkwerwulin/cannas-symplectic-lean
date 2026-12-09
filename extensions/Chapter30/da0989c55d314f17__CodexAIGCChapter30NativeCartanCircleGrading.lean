import CannasHarness.CodexAIGCChapter30NativeCartanCircleCohomology

/-! Exact degreewise positive differential for Homework 23(2b).
There are no unstated closed elements or missing boundaries in the
homogeneous degrees. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
noncomputable section

open scoped Polynomial
open CannasHarness.Smooth.Ch30CartanPoint (pointCartanWeight pointCartanWeight_even_equiv)

namespace CannasHarness.Smooth.Ch30CartanCircle

private def cartanCircleNeg : ℂ ≃ₗ[ℂ] ℂ where
  toFun z := -z
  invFun z := -z
  left_inv := neg_neg
  right_inv := neg_neg
  map_add' := neg_add
  map_smul' r z := (smul_neg r z).symm

/-- Identifying both eligible homogeneous coefficients gives the
actual odd-to-next-even Cartan operator as a linear equivalence. -/
def cartanCircleHomogeneousStep (k : ℕ) :
    pointCartanWeight (2*k) ≃ₗ[ℂ] pointCartanWeight (2*(k+1)) :=
  (pointCartanWeight_even_equiv k).trans
    (cartanCircleNeg.trans (pointCartanWeight_even_equiv (k+1)).symm)

/-- This is the actual coefficient differential, not just the
abstract assertion that the two grades have equal dimension. -/
theorem cartanCircleHomogeneousStep_exact (k : ℕ) (p : pointCartanWeight (2*k)) :
    cartanCircleD (0,p.val) = ((cartanCircleHomogeneousStep k p).val,0) := by
  let a := pointCartanWeight_even_equiv k p
  have hp : p.val = Polynomial.monomial k a :=
    (congrArg Subtype.val ((pointCartanWeight_even_equiv k).symm_apply_apply p)).symm
  have hq : (cartanCircleHomogeneousStep k p).val = Polynomial.monomial (k+1) (-a) := rfl
  rw [hp,hq]
  exact cartanCircleD_oddMonomial k a

theorem cartanCircleHomogeneousOdd_kernel (k : ℕ) :
    LinearMap.ker (cartanCircleHomogeneousStep k).toLinearMap = ⊥ :=
  LinearMap.ker_eq_bot.mpr (cartanCircleHomogeneousStep k).injective

theorem cartanCircleHomogeneousPositiveEven_boundaries (k : ℕ) :
    LinearMap.range (cartanCircleHomogeneousStep k).toLinearMap = ⊤ :=
  LinearMap.range_eq_top.mpr (cartanCircleHomogeneousStep k).surjective

end CannasHarness.Smooth.Ch30CartanCircle
