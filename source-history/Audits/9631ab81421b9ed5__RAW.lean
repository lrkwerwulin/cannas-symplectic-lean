import CannasHarness.Chapter26ActualSpNativeLieGroup

/-! Independent literal audit of the original quaternionic group, the true
readout/corestriction and the native Lie-group operations in its chosen
chart. The statement retains all four actual real quaternion components. -/
namespace CannasHarness.Smooth.Ch26CompactSymplectic.RAWSpLieGroup

open Matrix Topology
open scoped Matrix Quaternion ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℍ[ℝ]
local notation "G" => unitary Mat
local notation "K" => (spRealSkewModel n)
local notation "V" => n → n → Fin 4 → ℝ
local notation "c" => spRealCoordinateLin n
local notation "IK" => 𝓘(ℝ,K)

theorem literal_original_real_bilinear :
    ∃ B : V →L[ℝ] (V →L[ℝ] V), ∀ x y : V,
      B x y = c ((c).symm x * (c).symm y) := by
  refine ⟨spRealLeftCoordinateCLM,?_⟩
  intro x y
  rfl

theorem literal_original_real_linear_adjoint :
    ∃ A : V →L[ℝ] V, ∀ g : G, A (c g.val) = c (g⁻¹).val ∧
      ∀ i j : n, A (c g.val) i j =
        ![(g.val j i).re,-(g.val j i).imI,-(g.val j i).imJ,-(g.val j i).imK] := by
  refine ⟨spRealAdjointCLM,fun g => ⟨spActualGroup_coordinateInv g,?_⟩⟩
  intro i j
  rw [spRealAdjointCLM_apply,LinearEquiv.symm_apply_apply,
    spRealCoordinateLin_apply,Matrix.conjTranspose_apply]
  simp only [Quaternion.re_star,Quaternion.imI_star,Quaternion.imJ_star,Quaternion.imK_star]

theorem literal_original_prod_readout (g h : G) :
    spRealLeftCoordinateCLM (c g.val) (c h.val) = c (g.val*h.val) :=
  spActualGroup_coordinateMul g h

theorem literal_smooth_iff_original_four_coordinates {E H N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace N]
    [ChartedSpace H N] {J : ModelWithCorners ℝ E H} (f : N → G) :
    letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
    ContMDiff J IK ∞ f ↔ ContMDiff J (𝓘(ℝ,V)) ∞ (fun x => c (f x).val) :=
  actualSp_contMDiff_iff_coordinate_readout

theorem literal_native_group_operations :
    letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
    ContMDiff ((IK).prod IK) IK ∞ (fun p : G × G => p.1*p.2) ∧
      ContMDiff IK IK ∞ (fun q : G => q⁻¹) :=
  ⟨actualSp_native_mul_smooth,actualSp_native_inv_smooth⟩

theorem literal_native_group_same_atlas (Q : G) :
    letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
    chartAt K Q = spTranslatedCayleyChart Q ∧ LieGroup IK ∞ (unitary (Matrix n n ℍ[ℝ])) :=
  ⟨rfl,actualSp_native_lieGroup⟩

#print axioms literal_original_real_bilinear
#print axioms literal_original_real_linear_adjoint
#print axioms literal_original_prod_readout
#print axioms literal_smooth_iff_original_four_coordinates
#print axioms literal_native_group_operations
#print axioms literal_native_group_same_atlas

end
end CannasHarness.Smooth.Ch26CompactSymplectic.RAWSpLieGroup
