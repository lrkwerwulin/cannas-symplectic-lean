import CannasHarness.Chapter26ActualSUAmbientTangentBracket
import CannasHarness.Chapter26ActualSpecialUnitaryPerfect
import CannasHarness.Chapter26RealLieIdealDerivedSpan

/-! The previously established matrix bracket span is transported to the
genuine intrinsic GroupLieAlgebra of SU(n), using the already verified
Lie equivalence from its actual derivative of matrix inclusion. -/

namespace CannasHarness.Smooth.Ch26SpecialUnitary

open Ch26LieProduct
open scoped Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] actualSUChosenNormalAtlas actualSUChosenNormalManifold
  actualSUChosenNativeLieGroup actualSUSkewTraceModel_complete

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "S" => ActualSU n
local notation "IS" => 𝓘(ℝ,S)
local notation "𝔰" => GroupLieAlgebra IS G

local instance : LieGroup IS (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- The span of the actual intrinsic brackets is the whole Lie algebra in
the book's original SU size range. -/
theorem actualSU_intrinsic_perfect (hsize : 1 < Fintype.card n) :
    bracketSpan 𝔰 = ⊤ := by
  let e : 𝔰 ≃ₗ⁅ℝ⁆ S := actualSUTangentMatrixLieEquiv
  have hS : bracketSpan S = ⊤ := su_perfect hsize
  have hf : Function.Surjective (e.symm.toLieHom : S →ₗ⁅ℝ⁆ 𝔰) := e.symm.surjective
  have hm := map_bracketSpan_of_surjective e.symm.toLieHom hf
  rw [hS, Submodule.map_top, LinearMap.range_eq_top.mpr hf] at hm
  exact hm.symm

#print axioms actualSU_intrinsic_perfect

end
end CannasHarness.Smooth.Ch26SpecialUnitary
