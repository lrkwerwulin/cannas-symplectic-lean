import CannasHarness.CodexAIGCChapter30NativeCartanCircleTensor
import Mathlib.Algebra.Polynomial.Div
import Mathlib.LinearAlgebra.Isomorphisms

/-! Homework 23(2b): cohomology of the actual normalized Cartan
complex for the multiplication circle. Cycles are the even
polynomials and boundaries are exactly the multiples of X. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section

open Set Polynomial
open scoped Polynomial
open CannasHarness.Smooth.Ch30CartanPoint (pointCartanWeight pointCartanWeight_monomial)

namespace CannasHarness.Smooth.Ch30CartanCircle

def cartanCirclePolynomialCycles : Submodule ℂ CircleCartanCoefficients :=
  LinearMap.ker cartanCircleD

/-- A genuine odd polynomial cycle is zero, because X is not a
zero divisor in the actual polynomial ring. -/
theorem cartanCircleCycle_iff (p : CircleCartanCoefficients) :
    p ∈ cartanCirclePolynomialCycles ↔ p.2 = 0 := by
  constructor
  · intro h
    have h₀ : cartanCircleD p = 0 := h
    have h₁ : -(Polynomial.X*p.2) = 0 := congrArg Prod.fst h₀
    exact (mul_eq_zero.mp (neg_eq_zero.mp h₁)).resolve_left Polynomial.X_ne_zero
  · intro h
    change cartanCircleD p = 0
    apply Prod.ext
    · change -(Polynomial.X*p.2) = 0
      rw [h,mul_zero,neg_zero]
    · rfl

def cartanCircleCyclesEquiv : cartanCirclePolynomialCycles ≃ₗ[ℂ] Polynomial ℂ where
  toFun p := p.val.1
  invFun p := ⟨(p,0),(cartanCircleCycle_iff (p,0)).2 rfl⟩
  left_inv p := Subtype.ext (Prod.ext rfl ((cartanCircleCycle_iff p.val).1 p.property).symm)
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def cartanCircleDToCycles : CircleCartanCoefficients →ₗ[ℂ] cartanCirclePolynomialCycles :=
  cartanCircleD.codRestrict cartanCirclePolynomialCycles
    (fun p ↦ (cartanCircleCycle_iff (cartanCircleD p)).2 rfl)

def cartanCircleMappedBoundary : CircleCartanCoefficients →ₗ[ℂ] Polynomial ℂ :=
  cartanCircleCyclesEquiv.toLinearMap.comp cartanCircleDToCycles

/-- These are the actual boundaries in the above identified cycle space. -/
def cartanCirclePolynomialBoundaries : Submodule ℂ (Polynomial ℂ) :=
  LinearMap.range cartanCircleMappedBoundary

theorem cartanCircleBoundary_iff (p : Polynomial ℂ) :
    p ∈ cartanCirclePolynomialBoundaries ↔ Polynomial.X ∣ p := by
  constructor
  · rintro ⟨g, h⟩
    change -(Polynomial.X*g.2) = p at h
    exact ⟨-g.2,by rw [mul_neg,h]⟩
  · rintro ⟨q,rfl⟩
    refine ⟨(0,-q),?_⟩
    change -(Polynomial.X*(-q)) = Polynomial.X*q
    rw [mul_neg,neg_neg]

def cartanCircleConstantTerm : Polynomial ℂ →ₗ[ℂ] ℂ where
  toFun p := p.coeff 0
  map_add' p q := Polynomial.coeff_add p q 0
  map_smul' r p := Polynomial.coeff_smul r p 0

theorem cartanCircleConstantTerm_surjective : Function.Surjective cartanCircleConstantTerm := by
  intro a
  exact ⟨Polynomial.C a,Polynomial.coeff_C_zero⟩

theorem cartanCircleBoundary_eq_constantTerm_kernel :
    cartanCirclePolynomialBoundaries = LinearMap.ker cartanCircleConstantTerm := by
  ext p
  change p ∈ cartanCirclePolynomialBoundaries ↔ p.coeff 0 = 0
  rw [cartanCircleBoundary_iff,Polynomial.X_dvd_iff]

abbrev CircleCartanH := Polynomial ℂ ⧸ cartanCirclePolynomialBoundaries

/-- The actual quotient of cycles by boundaries is a copy of ℂ. -/
def cartanCircleHEquiv : CircleCartanH ≃ₗ[ℂ] ℂ :=
  (Submodule.quotEquivOfEq (R := ℂ) cartanCirclePolynomialBoundaries
    (LinearMap.ker cartanCircleConstantTerm) cartanCircleBoundary_eq_constantTerm_kernel).trans
    (cartanCircleConstantTerm.quotKerEquivOfSurjective cartanCircleConstantTerm_surjective)

theorem cartanCircleHEquiv_mk (p : Polynomial ℂ) :
    cartanCircleHEquiv (Submodule.Quotient.mk p) = p.coeff 0 := by
  unfold cartanCircleHEquiv
  rw [LinearEquiv.trans_apply,Submodule.quotEquivOfEq_mk,LinearMap.quotKerEquivOfSurjective_apply_mk]
  rfl

def cartanCircleEvenMonomial (k : ℕ) (a : ℂ) : CircleCartanCoefficients :=
  (Polynomial.monomial k a,0)

def cartanCircleOddMonomial (k : ℕ) (a : ℂ) : CircleCartanCoefficients :=
  (0,Polynomial.monomial k a)

/-- Degree of the geometric tensor monomials is 2k and 2k+1. -/
theorem cartanCircleEvenMonomial_degree (k : ℕ) (a : ℂ) :
    (cartanCircleEvenMonomial k a).1 ∈ pointCartanWeight (2*k) :=
  pointCartanWeight_monomial k a

theorem cartanCircleOddMonomial_degree (k : ℕ) (a : ℂ) :
    (cartanCircleOddMonomial k a).2 ∈ pointCartanWeight (2*k) :=
  pointCartanWeight_monomial k a

theorem cartanCircleD_evenMonomial (k : ℕ) (a : ℂ) :
    cartanCircleD (cartanCircleEvenMonomial k a) = 0 := by
  apply Prod.ext
  · change -(Polynomial.X*(0:Polynomial ℂ)) = 0
    rw [mul_zero,neg_zero]
  · rfl

/-- The actual degree-raising differential is −id from geometric
odd grade 2k+1 to positive even grade 2k+2, on their coefficient. -/
theorem cartanCircleD_oddMonomial (k : ℕ) (a : ℂ) :
    cartanCircleD (cartanCircleOddMonomial k a) = cartanCircleEvenMonomial (k+1) (-a) := by
  apply Prod.ext
  · change -(Polynomial.X*Polynomial.monomial k a) = Polynomial.monomial (k+1) (-a)
    rw [← Polynomial.monomial_one_one_eq_X,Polynomial.monomial_mul_monomial,one_mul,← map_neg,add_comm]
  · rfl

theorem cartanCircleOddMonomial_cycle_zero (k : ℕ) (a : ℂ)
    (h : cartanCircleOddMonomial k a ∈ cartanCirclePolynomialCycles) : a = 0 := by
  have hz : Polynomial.monomial k a = 0 :=
    (cartanCircleCycle_iff (cartanCircleOddMonomial k a)).1 h
  have hh := congrArg (fun p : Polynomial ℂ ↦ p.coeff k) hz
  rw [Polynomial.coeff_monomial_same,Polynomial.coeff_zero] at hh
  exact hh

theorem cartanCircle_positiveEven_class_zero (k : ℕ) (a : ℂ) :
    (Submodule.Quotient.mk (Polynomial.monomial (k+1) a) : CircleCartanH) = 0 := by
  apply cartanCircleHEquiv.injective
  rw [map_zero,cartanCircleHEquiv_mk]
  exact Polynomial.coeff_monomial_of_ne a (by omega)

theorem cartanCircle_constantClass (a : ℂ) :
    cartanCircleHEquiv (Submodule.Quotient.mk (Polynomial.C a)) = a := by
  rw [cartanCircleHEquiv_mk,Polynomial.coeff_C_zero]

end CannasHarness.Smooth.Ch30CartanCircle
