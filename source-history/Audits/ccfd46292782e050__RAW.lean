import CannasHarness.Chapter26ActualSUAmbientTangentBracket

/-! Independent exact formulations for the original intrinsic SU group
tangent, without replacing it by an already assumed matrix algebra. -/

namespace CannasRaw.Ch26ActualSUNativeTangent

open Matrix
open CannasHarness.Smooth.Ch26SpecialUnitary
open scoped Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] actualSUChosenNormalAtlas actualSUChosenNormalManifold
  actualSUChosenNativeLieGroup actualSUSkewTraceModel_complete

variable {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
local notation "G" => Matrix.specialUnitaryGroup n ℂ
local notation "S" => ActualSU n
local notation "Mat" => Matrix n n ℂ
local notation "IS" => 𝓘(ℝ,S)
local notation "IM" => 𝓘(ℝ,Mat)
local notation "𝔰" => GroupLieAlgebra IS G

local instance : LieGroup IS (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

theorem raw_actual_SU_unscaled_group_derivative :
    mfderiv IS IM (fun g : G => g.val) (1:G) = (suSubmodule n).subtypeL :=
  suMatrixReadout_mfderiv_at_one

theorem raw_actual_SU_invariant_field_matrix (g : G) (v : 𝔰) :
    mfderiv IS IM (fun q : G => q.val) g (mulInvariantVectorField v g) =
      g.val * (show S from v).val :=
  suMatrixReadout_pushes_leftInvariant g v

theorem raw_actual_SU_intrinsic_bracket (v w : 𝔰) :
    (show S from (⁅v,w⁆ : 𝔰)).val =
      (show S from v).val * (show S from w).val -
      (show S from w).val * (show S from v).val :=
  actualSU_native_tangent_matches_commutator v w

theorem raw_actual_SU_matrix_derivative_is_Lie_equiv :
    ∃ e : 𝔰 ≃ₗ⁅ℝ⁆ S, ∀ v : 𝔰,
      (e v).val = mfderiv IS IM (fun g : G => g.val) (1:G) v :=
  ⟨actualSUTangentMatrixLieEquiv, actualSUTangentMatrixLieEquiv_is_inclusion_derivative⟩

#print axioms raw_actual_SU_unscaled_group_derivative
#print axioms raw_actual_SU_invariant_field_matrix
#print axioms raw_actual_SU_intrinsic_bracket
#print axioms raw_actual_SU_matrix_derivative_is_Lie_equiv

end
end CannasRaw.Ch26ActualSUNativeTangent
