import CannasHarness.Chapter23ActualCircleStabilizerDichotomy

set_option autoImplicit false
set_option warningAsError true
open Set Function
namespace CannasHarness.Raw
open CannasHarness.Smooth.Chapter23CircleOrbitPeriod

theorem literal_actual_radian_orbit_fixed_or_finite_stabilizer {M : Type*}
    [TopologicalSpace M] [T2Space M]
    [AddAction (AddCircle (2 * Real.pi)) M] [ContinuousVAdd (AddCircle (2 * Real.pi)) M] (x : M) :
    let S := AddAction.stabilizer (AddCircle (2 * Real.pi)) x
    let O := AddAction.orbit (AddCircle (2 * Real.pi)) x
    (S = ⊤ ↔ O = {x}) ∧ (Finite S ↔ O ≠ {x}) := by
  have hp : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have h := actual_circle_stabilizer_top_iff_orbit_singleton (2 * Real.pi) x
  have hF := actual_circle_stabilizer_finite_iff_nonfixed (2 * Real.pi) hp x
  refine ⟨h,hF.trans ?_⟩
  constructor
  · rintro ⟨g,hg⟩ hS
    have hp' := AddAction.mem_orbit (γ:=AddCircle (2 * Real.pi)) x g
    rw [hS,Set.mem_singleton_iff] at hp'
    exact hg hp'
  · intro hS
    by_contra hn
    apply hS
    apply h.mp
    apply top_unique
    intro g _
    change g +ᵥ x = x
    by_contra hg
    exact hn ⟨g,hg⟩

#print axioms literal_actual_radian_orbit_fixed_or_finite_stabilizer
end CannasHarness.Raw
