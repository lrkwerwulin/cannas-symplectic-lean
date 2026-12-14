import CannasHarness.Chapter26ActualCommutativeGroupLieBracket
import CannasHarness.Chapter26RealLieIdealDerivedSpan
import Mathlib.LinearAlgebra.Dimension.Finite

/-! For an actual commutative Lie group the intrinsic commutator span
is zero. The book's perfectness criterion is therefore equivalent
to zero tangent dimension, not always false. -/

namespace CannasHarness.Smooth.Ch26Commutative

open Ch26LieProduct
open scoped Manifold ContDiff
noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] [TopologicalSpace G] [Group G] [ChartedSpace H G]
  (I : ModelWithCorners ℝ E H) [LieGroup I (minSmoothness ℝ 3) G]
local notation "𝔤" => GroupLieAlgebra I G

theorem nativeCommGroup_bracketSpan_eq_bot
    (hcomm : ∀ a b : G, a*b = b*a) : bracketSpan 𝔤 = ⊥ := by
  refine le_antisymm ?_ bot_le
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨v,w⟩,rfl⟩
  exact (Submodule.mem_bot ℝ).mpr (nativeCommGroupLieBracket_zero I hcomm v w)

theorem nativeCommGroup_perfect_iff_subsingleton
    (hcomm : ∀ a b : G, a*b = b*a) : bracketSpan 𝔤 = ⊤ ↔ Subsingleton 𝔤 := by
  rw [nativeCommGroup_bracketSpan_eq_bot I hcomm]
  constructor
  · intro h
    have hz (v : 𝔤) : v = 0 := by
      have hv : v ∈ (⊥ : Submodule ℝ 𝔤) := by
        rw [h]
        exact Submodule.mem_top
      exact (Submodule.mem_bot ℝ).mp hv
    exact ⟨fun v w => (hz v).trans (hz w).symm⟩
  · intro h
    letI := h
    apply top_unique
    intro v _
    exact (Submodule.mem_bot ℝ).mpr (Subsingleton.elim v 0)

/-- Exact positive finite-dimensional correction to the printed example.
This formulation is valid for any such commutative real Lie group, so
in particular for the compact ones to which the book's term applies. -/
theorem nativeCommGroup_not_perfect_iff_pos_finrank [FiniteDimensional ℝ E]
    (hcomm : ∀ a b : G, a*b = b*a) :
    bracketSpan 𝔤 ≠ ⊤ ↔ 0 < Module.finrank ℝ E := by
  constructor
  · intro h
    apply Nat.pos_of_ne_zero
    intro hzero
    have hs : Subsingleton E := Module.finrank_zero_iff.mp hzero
    exact h ((nativeCommGroup_perfect_iff_subsingleton I hcomm).mpr hs)
  · intro hp h
    have hs : Subsingleton E := (nativeCommGroup_perfect_iff_subsingleton I hcomm).mp h
    exact (Nat.ne_of_gt hp) (Module.finrank_zero_iff.mpr hs)

#print axioms nativeCommGroup_bracketSpan_eq_bot
#print axioms nativeCommGroup_perfect_iff_subsingleton
#print axioms nativeCommGroup_not_perfect_iff_pos_finrank

end
end CannasHarness.Smooth.Ch26Commutative
