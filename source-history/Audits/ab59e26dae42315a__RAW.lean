import CannasHarness.Chapter23ActualCircleOrbitPeriod

set_option autoImplicit false
set_option warningAsError true
open Set

namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem actualRadianOrbitParameterFiber {X : Type*}
    [AddAction (AddCircle (2 * Real.pi)) X] (x : X)
    [Finite (AddAction.stabilizer (AddCircle (2 * Real.pi)) x)] (s t : ℝ) :
    (s : AddCircle (2 * Real.pi)) +ᵥ x = (t : AddCircle (2 * Real.pi)) +ᵥ x ↔
      ∃ j : ℤ, j • (2 * Real.pi /
        (Nat.card (AddAction.stabilizer (AddCircle (2 * Real.pi)) x) : ℝ)) = s - t :=
  actual_circle_same_orbit_parameter_iff (2 * Real.pi)
    (mul_pos (by norm_num) Real.pi_pos) x s t

theorem actualRadianLeastPositiveReturn {X : Type*}
    [AddAction (AddCircle (2 * Real.pi)) X] (x : X)
    [Finite (AddAction.stabilizer (AddCircle (2 * Real.pi)) x)] :
    IsLeast {t : ℝ | 0 < t ∧ (t : AddCircle (2 * Real.pi)) +ᵥ x = x}
      (2 * Real.pi / (Nat.card (AddAction.stabilizer (AddCircle (2 * Real.pi)) x) : ℝ)) :=
  radian_circle_least_positive_return x

#print axioms actualRadianOrbitParameterFiber
#print axioms actualRadianLeastPositiveReturn
end CannasHarness.Raw
