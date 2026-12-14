import CannasHarness.Chapter26ActualUIntrinsicTraceObstruction

namespace CannasHarness.Smooth.Ch26FullUnitary.RAWTrace

open Matrix
open scoped Matrix.Norms.Operator ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  actualU_native_lieGroup actualURealSkew_complete

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "G" => Matrix.unitaryGroup n ℂ
local notation "K" => URealSkew n
local notation "IU" => 𝓘(ℝ,K)
local notation "𝔲" => GroupLieAlgebra IU G

local instance : LieGroup IU (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

theorem literal_matrix_inclusion_derivative_and_bracket (v w : 𝔲) :
    mfderiv IU 𝓘(ℝ,Matrix n n ℂ) (fun q : G => q.val) (1:G) v = (show K from v).val ∧
      (show K from (⁅v,w⁆ : 𝔲)).val =
        (show K from v).val*(show K from w).val - (show K from w).val*(show K from v).val :=
  ⟨DFunLike.congr_fun (uMatrixReadout_mfderiv_at_one (n:=n)) v,
    actualU_native_tangent_matches_commutator v w⟩

theorem literal_original_positive_size_unitary [Nonempty n] :
    CompactSpace G ∧ LieGroup IU ∞ G ∧
      Submodule.span ℝ (Set.range fun p : 𝔲 × 𝔲 => (⁅p.1,p.2⁆ : 𝔲)) ≠ ⊤ :=
  actualU_printed_compact_nonperfect (n:=n)

theorem literal_intrinsic_central_trace_obstruction [Nonempty n] :
    ∃ z : 𝔲, (show K from z).val = Complex.I • (1 : Matrix n n ℂ) ∧
      (∀ v : 𝔲, (⁅z,v⁆ : 𝔲) = 0) ∧
      Matrix.trace (show K from z).val ≠ 0 ∧
      ∀ v w : 𝔲, Matrix.trace (show K from (⁅v,w⁆ : 𝔲)).val = 0 :=
  ⟨uNativeImaginaryIdentity (n:=n),rfl,uNativeImaginaryIdentity_central (n:=n),
    uIntrinsicTrace_imaginaryIdentity_ne_zero (n:=n),uIntrinsicTrace_bracket_zero (n:=n)⟩

#print axioms literal_matrix_inclusion_derivative_and_bracket
#print axioms literal_original_positive_size_unitary
#print axioms literal_intrinsic_central_trace_obstruction

end
end CannasHarness.Smooth.Ch26FullUnitary.RAWTrace
