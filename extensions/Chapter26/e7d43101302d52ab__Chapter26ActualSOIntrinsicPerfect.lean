import CannasHarness.Chapter26ActualSOAmbientTangentBracket
import CannasHarness.Chapter26RealLieIdealDerivedSpan

/-! Transport the verified spanning of actual real skew matrix commutators
to the intrinsic Lie algebra of the original determinant-one group.
The transport is the already verified differential of matrix inclusion. -/

namespace CannasHarness.Smooth.Ch26Orthogonal

open Ch26LieProduct
open scoped Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] actualSOTranslatedCayleyAtlas actualSOTranslatedCayleyManifold
  actualSO_native_lieGroup actualSkew_complete

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => ActualSO n
local notation "S" => ActualSkew n
local notation "IS" => 𝓘(ℝ,S)
local notation "𝔰" => GroupLieAlgebra IS G

local instance : LieGroup IS (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- The ordinary commutator span of the actual left-invariant-field Lie
algebra, not just that of its real matrix model, is the whole algebra. -/
theorem actualSO_intrinsic_perfect (hsize : 2 < Fintype.card n) :
    bracketSpan 𝔰 = ⊤ := by
  let e : 𝔰 ≃ₗ⁅ℝ⁆ S := actualSOTangentMatrixLieEquiv
  have hS : bracketSpan S = ⊤ := actual_so_brackets_span hsize
  have hf : Function.Surjective (e.symm.toLieHom : S →ₗ⁅ℝ⁆ 𝔰) := e.symm.surjective
  have hm := map_bracketSpan_of_surjective e.symm.toLieHom hf
  rw [hS, Submodule.map_top, LinearMap.range_eq_top.mpr hf] at hm
  exact hm.symm

#print axioms actualSO_intrinsic_perfect

end
end CannasHarness.Smooth.Ch26Orthogonal
