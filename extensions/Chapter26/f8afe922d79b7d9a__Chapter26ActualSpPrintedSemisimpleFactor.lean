import CannasHarness.Chapter26ActualSpIntrinsicPerfect
import CannasHarness.Chapter26ActualSpRealCoordinateCompact

/-! The original Sp(n) factor in the printed range n > 1: the literal
quaternion group is compact with its inherited topology, is a native smooth
Lie group in that topology, and its original intrinsic bracket span is top. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Ch26LieProduct
open scoped Matrix Quaternion ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar
  actualSpTranslatedCayleyAtlas actualSpTranslatedCayleyManifold actualSp_native_lieGroup
  actualSpSkewCoordinateComplete

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => unitary (Matrix n n ℍ[ℝ])
local notation "K" => (spRealSkewModel n)
local notation "IK" => 𝓘(ℝ,K)

local instance : LieGroup IK (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- The positive Sp(n) factor in the author's literal n > 1 range,
without any artificial connectivity or radical assumption. -/
theorem actualSp_printed_semisimple_factor (_hsize : 1 < Fintype.card n) :
    CompactSpace G ∧ LieGroup IK ∞ G ∧ bracketSpan (GroupLieAlgebra IK G) = ⊤ :=
  ⟨actualSpGroup_realCoord_compact,actualSp_native_lieGroup,actualSp_intrinsic_perfect⟩

#print axioms actualSp_printed_semisimple_factor

end
end CannasHarness.Smooth.Ch26CompactSymplectic
