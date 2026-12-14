import CannasHarness.Chapter26ActualSpNativeTangentLieEquiv

/-! Independent literal audit of the original chart derivative and the
true intrinsic Lie algebra of the literal quaternionic unitary group. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic.RAWSpTangent

open Matrix Topology
open scoped Matrix Quaternion ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar
  actualSpTranslatedCayleyAtlas actualSpTranslatedCayleyManifold actualSp_native_lieGroup
  actualSpSkewCoordinateComplete

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℍ[ℝ]
local notation "G" => unitary Mat
local notation "K" => (spRealSkewModel n)
local notation "V" => SpRealMatrixCoordinates n
local notation "c" => spRealCoordinateLin n
local notation "IK" => 𝓘(ℝ,K)
local notation "IV" => 𝓘(ℝ,V)
local notation "𝔤" => GroupLieAlgebra IK G

local instance rawSp_native_three : LieGroup IK (minSmoothness ℝ 3) G := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact LieGroup.of_le (n := ∞) (WithTop.coe_le_coe.mpr le_top)

theorem literal_actual_inverse_cayley_derivative :
    HasFDerivAt (fun x : K => c ((actualSpIdentityCayleyChart n).symm x).val)
      ((2:ℝ) • (spRealSkewModel n).subtypeL) (0:K) :=
  actualSpIdentityCayleyParametrization_fderiv_at_zero

theorem literal_actual_manifold_readout_derivative :
    mfderiv IK IV (fun q : unitary (Matrix n n ℍ[ℝ]) => c q.val) 1 =
      (2:ℝ) • (spRealSkewModel n).subtypeL :=
  spCoordinateReadout_mfderiv_at_one

theorem literal_actual_invariant_field_derivative (g : G) (u : 𝔤) :
    mfderiv IK IV (fun q : G => c q.val) g (mulInvariantVectorField u g) =
      c (g.val * ((2:ℝ) • (c).symm (show K from u).val)) :=
  spCoordinateReadout_pushes_leftInvariant g u

theorem literal_true_image_skew (u : 𝔤) :
    (actualSpTangentMatrixLieEquiv u).valᴴ = -(actualSpTangentMatrixLieEquiv u).val :=
  (actualSpTangentMatrixLieEquiv u).prop

theorem literal_original_lie_equiv :
    ∃ e : GroupLieAlgebra IK (unitary (Matrix n n ℍ[ℝ])) ≃ₗ⁅ℝ⁆ ↥(spSubmodule n),
      ∀ u : 𝔤, c (e u).val = mfderiv IK IV (fun q : G => c q.val) 1 u ∧
        (e u).val = (2:ℝ) • (c).symm (show K from u).val :=
  ⟨actualSpTangentMatrixLieEquiv,fun u => ⟨
    actualSpTangentMatrixLieEquiv_is_inclusion_derivative u,
    actualSpTangentMatrixLieEquiv_val u⟩⟩

theorem literal_actual_bracket_is_whole_commutator (u v : 𝔤) :
    (actualSpTangentMatrixLieEquiv (⁅u,v⁆ : 𝔤)).val =
      (actualSpTangentMatrixLieEquiv u).val*(actualSpTangentMatrixLieEquiv v).val -
      (actualSpTangentMatrixLieEquiv v).val*(actualSpTangentMatrixLieEquiv u).val := by
  simp only [actualSpTangentMatrixLieEquiv_val,actualSp_native_tangent_matches_commutator]

#print axioms literal_actual_inverse_cayley_derivative
#print axioms literal_actual_manifold_readout_derivative
#print axioms literal_actual_invariant_field_derivative
#print axioms literal_true_image_skew
#print axioms literal_original_lie_equiv
#print axioms literal_actual_bracket_is_whole_commutator

end
end CannasHarness.Smooth.Ch26CompactSymplectic.RAWSpTangent
