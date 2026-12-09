import CannasHarness.CodexAIGCChapter27SelfAdjointCongruence
import Mathlib.Analysis.Normed.Ring.Units

set_option autoImplicit false
open Set Topology
namespace CannasHarness.Smooth.Ch27LocalCongruenceIsUnit

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]
  [StarRing R] [StarModule ℝ R] [CompleteSpace R]
local notation "SA" => (selfAdjoint.submodule ℝ R : Type _)

/-- On a shrunk open neighborhood, the same normalized congruence is a unit. -/
theorem exists_local_unit_congruence (hstar : Continuous (star : R → R))
    (D K : SA) (hDK : (D : R) * (K : R) = 1) (hKD : (K : R) * (D : R) = 1) :
    ∃ U : Set SA, IsOpen U ∧ D ∈ U ∧
      ∃ B : SA → R, ContinuousOn B U ∧ B D = 1 ∧
        ∀ A ∈ U, IsUnit (B A) ∧ star (B A) * (D : R) * B A = (A : R) := by
  obtain ⟨U, hU, hD, B, hB, hcenter, hidentity⟩ :=
    Ch27SelfAdjointCongruence.exists_local_congruence hstar D K hDK hKD
  let U' : Set SA := U ∩ B ⁻¹' {x : R | IsUnit x}
  have hU' : IsOpen U' := hB.isOpen_inter_preimage hU Units.isOpen
  have hD' : D ∈ U' := ⟨hD, by change IsUnit (B D); rw [hcenter]; exact isUnit_one⟩
  refine ⟨U', hU', hD', B, hB.mono inter_subset_left, hcenter, ?_⟩
  intro A hA
  exact ⟨hA.2, hidentity A hA.1⟩

end CannasHarness.Smooth.Ch27LocalCongruenceIsUnit
