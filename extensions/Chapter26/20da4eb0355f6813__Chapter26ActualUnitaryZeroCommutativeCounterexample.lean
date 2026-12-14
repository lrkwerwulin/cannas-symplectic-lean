import CannasHarness.Chapter26ActualCommutativePerfectCriterion
import CannasHarness.Chapter26ActualUAmbientTangentDerivative
import CannasHarness.Chapter26ActualUCompact

/-! The genuine compact zero-dimensional unitary group is a boundary
case of the printed commutative example. Reuse its actual already
verified inherited Gram atlas. No new group model or atlas is built. -/

namespace CannasHarness.Smooth.Ch26Commutative

open Matrix Ch26LieProduct Ch26FullUnitary
open scoped Matrix.Norms.Operator ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

local notation "G₀" => Matrix.unitaryGroup (Fin 0) ℂ
local notation "K₀" => URealSkew (Fin 0)
local notation "I₀" => 𝓘(ℝ,K₀)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  actualU_native_lieGroup actualURealSkew_complete

local instance actualUzeroNativeThree : LieGroup I₀ (minSmoothness ℝ 3) G₀ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

theorem actualUzeroOriginalGroup_subsingleton : Subsingleton G₀ := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  apply Matrix.ext
  intro i j
  exact i.elim0

theorem actualUzeroOriginalSkewModel_subsingleton : Subsingleton K₀ := by
  refine ⟨fun a b => Subtype.ext ?_⟩
  apply Matrix.ext
  intro i j
  exact i.elim0

theorem actualUzeroOriginalGroup_commutative (a b : G₀) : a*b = b*a := by
  letI := actualUzeroOriginalGroup_subsingleton
  exact Subsingleton.elim _ _

theorem actualUzero_original_dimension : Module.finrank ℝ K₀ = 0 := by
  letI := actualUzeroOriginalSkewModel_subsingleton
  exact Module.finrank_zero_of_subsingleton

theorem actualUzero_is_perfect : bracketSpan (GroupLieAlgebra I₀ G₀) = ⊤ :=
  (nativeCommGroup_perfect_iff_subsingleton I₀ actualUzeroOriginalGroup_commutative).mpr
    actualUzeroOriginalSkewModel_subsingleton

theorem actualUzero_lie_boundary_counterexample :
    CompactSpace G₀ ∧ LieGroup I₀ ∞ G₀ ∧
      (∀ a b : G₀, a*b = b*a) ∧ Module.finrank ℝ K₀ = 0 ∧
      bracketSpan (GroupLieAlgebra I₀ G₀) = ⊤ :=
  ⟨actualU_group_compactSpace,actualU_native_lieGroup,
    actualUzeroOriginalGroup_commutative,actualUzero_original_dimension,actualUzero_is_perfect⟩

#print axioms actualUzeroOriginalGroup_subsingleton
#print axioms actualUzero_original_dimension
#print axioms actualUzero_is_perfect
#print axioms actualUzero_lie_boundary_counterexample

end
end CannasHarness.Smooth.Ch26Commutative
