import CannasHarness.Chapter26ActualSUPrintedSemisimpleFactor

/-! Tests the literal SU(n) factor as a compact Lie group and the full
intrinsic commutator span in the book's exact n>1 range. -/

namespace CannasRaw.Ch26ActualSUPrintedFactor

open CannasHarness.Smooth.Ch26SpecialUnitary
open scoped Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] actualSUChosenNormalAtlas actualSUChosenNormalManifold
  actualSUChosenNativeLieGroup actualSUSkewTraceModel_complete

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "S" => ActualSU n
local notation "IS" => 𝓘(ℝ,S)
local notation "𝔰" => GroupLieAlgebra IS G

local instance [Nonempty n] : LieGroup IS (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

theorem raw_actual_SU_printed_factor (h : 1 < Fintype.card n) :
    letI : Nonempty n := suPrintedSizeNonempty h
    CompactSpace G ∧ LieGroup IS ∞ G ∧
      Submodule.span ℝ (Set.range fun ab : 𝔰 × 𝔰 => (⁅ab.1,ab.2⁆ : 𝔰)) = ⊤ :=
  actualSU_printed_semisimple_factor h

theorem raw_actual_SU_two_first_printed_size :
    letI : Nonempty (Fin 2) := ⟨0⟩
    let K := ActualSU (Fin 2)
    let M := Matrix.specialUnitaryGroup (Fin 2) ℂ
    CompactSpace M ∧ LieGroup (𝓘(ℝ,K)) ∞ M ∧
      Submodule.span ℝ (Set.range fun ab :
        GroupLieAlgebra (𝓘(ℝ,K)) M × GroupLieAlgebra (𝓘(ℝ,K)) M =>
        (⁅ab.1,ab.2⁆ : GroupLieAlgebra (𝓘(ℝ,K)) M)) = ⊤ :=
  raw_actual_SU_printed_factor (n := Fin 2) (by decide)

#print axioms raw_actual_SU_printed_factor
#print axioms raw_actual_SU_two_first_printed_size

end
end CannasRaw.Ch26ActualSUPrintedFactor
