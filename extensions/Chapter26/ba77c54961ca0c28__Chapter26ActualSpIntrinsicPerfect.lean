import CannasHarness.Chapter26ActualSpNativeTangentLieEquiv
import CannasHarness.Chapter26ActualCompactSymplecticPerfect
import CannasHarness.Chapter26RealLieIdealDerivedSpan

/-! Transport the previously verified *actual commutator span* on skew
quaternion matrices into the actual intrinsic Lie algebra of Sp(n).
No claim about perfection is deduced from a solvable radical theorem. -/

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
local notation "𝔤" => GroupLieAlgebra IK G

local instance : LieGroup IK (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

/-- In the actual native tangent Lie algebra the original real bracket
span fills the whole algebra. The algebraic proof in fact holds for any
finite size; the printed example selects n > 1. -/
theorem actualSp_intrinsic_perfect : bracketSpan 𝔤 = ⊤ := by
  let e : 𝔤 ≃ₗ⁅ℝ⁆ ActualSp n := actualSpTangentMatrixLieEquiv
  have hS : bracketSpan (ActualSp n) = ⊤ := sp_perfect (n := n)
  have he : Function.Surjective (e.symm.toLieHom : ActualSp n →ₗ⁅ℝ⁆ 𝔤) := e.symm.surjective
  have hm := map_bracketSpan_of_surjective e.symm.toLieHom he
  rw [hS,Submodule.map_top,LinearMap.range_eq_top.mpr he] at hm
  exact hm.symm

#print axioms actualSp_intrinsic_perfect

end
end CannasHarness.Smooth.Ch26CompactSymplectic
