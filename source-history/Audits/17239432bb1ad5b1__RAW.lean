import CannasHarness.Chapter23ActualShortCircleOrbitHomeo

set_option autoImplicit false
set_option warningAsError true

namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem literalShortRadianOrbitHomeo {X : Type*} [TopologicalSpace X] [T2Space X]
    [AddAction (AddCircle (2 * Real.pi)) X] [ContinuousVAdd (AddCircle (2 * Real.pi)) X]
    (x : X) [Finite (AddAction.stabilizer (AddCircle (2 * Real.pi)) x)] :
    ∃ e : AddCircle (2 * Real.pi /
        (Nat.card (AddAction.stabilizer (AddCircle (2 * Real.pi)) x) : ℝ)) ≃ₜ
        AddAction.orbit (AddCircle (2 * Real.pi)) x,
      ∀ t : ℝ, (e (t : AddCircle (2 * Real.pi /
          (Nat.card (AddAction.stabilizer (AddCircle (2 * Real.pi)) x) : ℝ))) : X) =
        (t : AddCircle (2 * Real.pi)) +ᵥ x := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  exact ⟨actualShortOrbitHomeo (2 * Real.pi) hp x, actualShortOrbitHomeo_apply_mk (2 * Real.pi) hp x⟩

#print axioms literalShortRadianOrbitHomeo
end CannasHarness.Raw
