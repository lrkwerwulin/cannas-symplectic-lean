import CannasHarness.Chapter26ActualSpPrintedSemisimpleFactor

/-! Literal printed Sp(n) factor. Check the actual group carrier, inherited
topology, original smooth atlas and the expanded full commutator span. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic.RAWSpPrintedFactor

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
local notation "𝔤" => GroupLieAlgebra IK G

local instance : LieGroup IK (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

theorem literal_actual_sp_printed_factor (h : 1 < Fintype.card n) :
    CompactSpace (unitary (Matrix n n ℍ[ℝ])) ∧ LieGroup IK ∞ G ∧
    Submodule.span ℝ (Set.range fun ab : 𝔤 × 𝔤 => (⁅ab.1,ab.2⁆ : 𝔤)) = ⊤ :=
  actualSp_printed_semisimple_factor h

theorem literal_actual_sp_first_printed_size :
    let S := spRealSkewModel (Fin 2)
    let M := unitary (Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    CompactSpace M ∧ LieGroup (𝓘(ℝ,S)) ∞ M ∧
      Submodule.span ℝ (Set.range fun ab :
        GroupLieAlgebra (𝓘(ℝ,S)) M × GroupLieAlgebra (𝓘(ℝ,S)) M =>
        (⁅ab.1,ab.2⁆ : GroupLieAlgebra (𝓘(ℝ,S)) M)) = ⊤ :=
  literal_actual_sp_printed_factor (n := Fin 2) (by decide)

#print axioms literal_actual_sp_printed_factor
#print axioms literal_actual_sp_first_printed_size

end
end CannasHarness.Smooth.Ch26CompactSymplectic.RAWSpPrintedFactor
