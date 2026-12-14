import CannasHarness.Chapter26ActualSUIntrinsicPerfect
import CannasHarness.Chapter26ActualSUCompact

/-! The actual special-unitary factor in the original range n>1:
compactness of the original subset, real smooth group operations,
and perfection of the genuine intrinsic Lie algebra. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Ch26LieProduct
open scoped Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] actualSUChosenNormalAtlas actualSUChosenNormalManifold
  actualSUChosenNativeLieGroup actualSUSkewTraceModel_complete

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "S" => ActualSU n
local notation "IS" => 𝓘(ℝ,S)

omit [DecidableEq n] in
theorem suPrintedSizeNonempty (hsize : 1 < Fintype.card n) : Nonempty n :=
  Fintype.card_pos_iff.mp ((by decide : 0 < (1:ℕ)).trans hsize)

local instance [Nonempty n] : LieGroup IS (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- No nonemptiness or connectivity assumption is added to the stated
size hypothesis. The book's SU factor here uses compactness and the
intrinsic commutator span, and is independent of SO or Sp. -/
theorem actualSU_printed_semisimple_factor (hsize : 1 < Fintype.card n) :
    letI : Nonempty n := suPrintedSizeNonempty hsize
    CompactSpace G ∧ LieGroup IS ∞ G ∧ bracketSpan (GroupLieAlgebra IS G) = ⊤ := by
  letI : Nonempty n := suPrintedSizeNonempty hsize
  exact ⟨actualSU_group_compactSpace, actualSUChosenNativeLieGroup, actualSU_intrinsic_perfect hsize⟩

#print axioms actualSU_printed_semisimple_factor

end
end CannasHarness.Smooth.Ch26SpecialUnitary
