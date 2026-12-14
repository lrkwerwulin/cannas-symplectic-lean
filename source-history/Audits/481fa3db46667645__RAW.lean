import CannasHarness.Chapter26ActualUnitaryZeroCommutativeCounterexample
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace CannasHarness.Smooth.Ch26Commutative.RAW

open Matrix Ch26FullUnitary
open scoped Matrix.Norms.Operator ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

section General

variable {E H G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] [TopologicalSpace G] [Group G] [ChartedSpace H G]
  (J : ModelWithCorners ℝ E H) [LieGroup J (minSmoothness ℝ 3) G]

local notation "L" => GroupLieAlgebra J G

theorem literal_actual_commutative_tangent_bracket [FiniteDimensional ℝ E]
    (hcomm : ∀ a b : G, a*b=b*a) :
    ∀ v w : L, (⁅v,w⁆ : L) = 0 := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact nativeCommGroupLieBracket_zero J hcomm

theorem literal_actual_commutative_pos_rank_iff [FiniteDimensional ℝ E]
    (hcomm : ∀ a b : G, a*b=b*a) :
    (Submodule.span ℝ (Set.range fun p : L × L => (⁅p.1,p.2⁆ : L)) ≠ ⊤) ↔
      0 < Module.finrank ℝ E := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact nativeCommGroup_not_perfect_iff_pos_finrank J hcomm

end General

local notation "G₀" => Matrix.unitaryGroup (Fin 0) ℂ
local notation "K₀" => URealSkew (Fin 0)
local notation "I₀" => 𝓘(ℝ,K₀)

attribute [local instance] actualUTranslatedNormalAtlas actualUTranslatedNormalManifold
  actualU_native_lieGroup actualURealSkew_complete

local instance : LieGroup I₀ (minSmoothness ℝ 3) G₀ := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

theorem literal_actual_compact_commutative_zero_boundary :
    CompactSpace G₀ ∧
      @LieGroup ℝ _ K₀ _ K₀ _ _ I₀ ∞ G₀ _ _ (actualUTranslatedNormalAtlas (Fin 0)) ∧
      (∀ a b : G₀, a*b=b*a) ∧ Module.finrank ℝ K₀ = 0 ∧
      Submodule.span ℝ (Set.range (fun p : GroupLieAlgebra I₀ G₀ × GroupLieAlgebra I₀ G₀ =>
         (⁅p.1,p.2⁆ : GroupLieAlgebra I₀ G₀))) = ⊤ :=
  actualUzero_lie_boundary_counterexample

#print axioms literal_actual_commutative_tangent_bracket
#print axioms literal_actual_commutative_pos_rank_iff
#print axioms literal_actual_compact_commutative_zero_boundary

end
end CannasHarness.Smooth.Ch26Commutative.RAW
