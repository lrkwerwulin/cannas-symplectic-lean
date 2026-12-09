import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

namespace CannasHarness.Smooth.Ch27EvenRankFence

/-- Even dimension supplies exactly the rank disjunction used in the
local signed-height model, including the zero-dimensional case. -/
theorem subsingleton_or_one_lt_rank_of_even_finrank
    (E : Type*) [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (he : Even (Module.finrank ℝ E)) : Subsingleton E ∨ 1 < Module.rank ℝ E := by
  by_cases hz : Module.finrank ℝ E = 0
  · exact Or.inl (Module.finrank_zero_iff.mp hz)
  · right
    have h : 1 < Module.finrank ℝ E := by
      obtain ⟨k,hk⟩ := he
      omega
    rw [← Module.finrank_eq_rank ℝ E]
    exact_mod_cast h

end CannasHarness.Smooth.Ch27EvenRankFence
