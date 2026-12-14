import CannasHarness.Chapter26ActualSOAmbientTangentBracket

open Matrix
open CannasHarness.Smooth.Ch26Orthogonal
open scoped Matrix.Norms.Operator ContDiff Manifold
set_option backward.isDefEq.respectTransparency false
noncomputable section

attribute [local instance] actualSOTranslatedCayleyAtlas actualSOTranslatedCayleyManifold
  actualSO_native_lieGroup actualSkew_complete

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => (Matrix.specialOrthogonalGroup n ℝ)
local notation "S" => ActualSkew n
local notation "M" => Matrix n n ℝ
local notation "IS" => 𝓘(ℝ,S)
local notation "IM" => 𝓘(ℝ,M)
local notation "𝔰" => GroupLieAlgebra IS G

local instance : LieGroup IS (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

theorem raw_true_SO_readout_derivative_at_identity :
    mfderiv IS IM (fun q : G => q.val) (1:G) = (2:ℝ) • (actualSkewMatrices n).subtypeL :=
  soMatrixReadout_mfderiv_at_one

theorem raw_true_SO_intrinsic_bracket_matrix_formula (v w : 𝔰) :
    (2:ℝ) • (show S from (⁅v,w⁆ : 𝔰)).val =
      ((2:ℝ) • (show S from v).val)*((2:ℝ) • (show S from w).val) -
      ((2:ℝ) • (show S from w).val)*((2:ℝ) • (show S from v).val) :=
  actualSO_native_tangent_matches_commutator v w

theorem raw_true_SO_matrix_lie_equiv_is_derivative :
    ∃ e : 𝔰 ≃ₗ⁅ℝ⁆ S, ∀ v : 𝔰, (e v).val =
      mfderiv IS IM (fun q : G => q.val) (1:G) v :=
  ⟨actualSOTangentMatrixLieEquiv,actualSOTangentMatrixLieEquiv_is_inclusion_derivative⟩

#print axioms raw_true_SO_readout_derivative_at_identity
#print axioms raw_true_SO_intrinsic_bracket_matrix_formula
#print axioms raw_true_SO_matrix_lie_equiv_is_derivative
