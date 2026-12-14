import CannasHarness.Chapter26ActualSOIntrinsicPerfect
import CannasHarness.Chapter26ActualSOCompact

/-! The corrected SO(n) factor of the classical group example in
Cannas da Silva, §26.3. The book's criterion is compactness and perfection
of the intrinsic Lie algebra. The printed SO(2) failure is a separate
verified counterexample, not part of this positive statement. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Ch26LieProduct
open scoped Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] actualSOTranslatedCayleyAtlas actualSOTranslatedCayleyManifold
  actualSO_native_lieGroup actualSkew_complete

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => (Matrix.specialOrthogonalGroup n ℝ)
local notation "S" => ActualSkew n
local notation "IS" => 𝓘(ℝ,S)
local notation "𝔰" => GroupLieAlgebra IS G

local instance : LieGroup IS (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- The original SO(n) subtype is a compact smooth Lie group with perfect
intrinsic Lie algebra in dimension at least three. -/
theorem actualSO_corrected_semisimple_factor (hsize : 2 < Fintype.card n) :
    CompactSpace G ∧ LieGroup IS ∞ G ∧ bracketSpan 𝔰 = ⊤ :=
  ⟨actualSO_compactSpace, actualSO_native_lieGroup, actualSO_intrinsic_perfect hsize⟩

#print axioms actualSO_corrected_semisimple_factor

end
end CannasHarness.Smooth.Ch26Orthogonal
