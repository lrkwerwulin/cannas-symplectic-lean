import CannasHarness.Chapter29LiteralBookSpherePhaseClock

set_option autoImplicit false
set_option quotPrecheck false
set_option warningAsError true
set_option maxHeartbeats 1300000
noncomputable section

open Set Function Complex
open scoped BigOperators
namespace CannasHarness.Chapter29LiteralBookGeometricClockMonomial
open CannasHarness.Chapter29LiteralBookCylinderSphere
open CannasHarness.Chapter29LiteralBookSpherePeriodRotation
open CannasHarness.Chapter29LiteralBookSpherePhaseClock

theorem bookGeometricClock_mul_int (x : ℝ) (n : ℤ) :
    P (x * (n : ℝ)) = (P x)^n := by
  rw [phaseClock_apply,phaseClock_apply]
  have h : ((x * (n : ℝ) : ℝ) : ℂ) * bookSpherePeriodRate =
      (n : ℂ) * ((x : ℂ) * bookSpherePeriodRate) := by
    push_cast
    ring
  rw [h,Complex.exp_int_mul]

theorem bookGeometricClock_sum {J : Type} (s : Finset J) (v : J → ℝ) :
    P (∑ j ∈ s, v j) = ∏ j ∈ s, P (v j) := by
  rw [phaseClock_apply,Complex.ofReal_sum,Finset.sum_mul,Complex.exp_sum]
  rfl

/-- Signed powers of the very same physical complex phase, with
invertible negative powers and the same exact unit-period clock. -/
theorem bookGeometricClock_monomial {J : Type} [Fintype J] (v : J → ℝ) (a : J → ℤ) :
    P (∑ j : J, v j * (a j : ℝ)) = ∏ j : J, (P (v j))^(a j) := by
  rw [bookGeometricClock_sum]
  exact Finset.prod_congr rfl (fun j _ => bookGeometricClock_mul_int (v j) (a j))

theorem bookGeometricPhaseFamily_real_lifts {J : Type} (u : J → BookUnitPhase) :
    ∃ v : J → ℝ, ∀ j : J, bookSpherePeriodPhase (v j) = u j := by
  choose v hv using fun j : J => phaseClock_surjective (u j)
  exact ⟨v,hv⟩

#print axioms bookGeometricClock_mul_int
#print axioms bookGeometricClock_sum
#print axioms bookGeometricClock_monomial
#print axioms bookGeometricPhaseFamily_real_lifts
end CannasHarness.Chapter29LiteralBookGeometricClockMonomial
