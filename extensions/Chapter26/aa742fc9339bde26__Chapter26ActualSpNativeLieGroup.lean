import CannasHarness.Chapter26ActualSpCoordinateSmoothCriterion
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-! The actual quaternionic unitary subgroup is a smooth Lie group for
the actual translated Cayley atlas. Original multiplication is the
already verified continuous real bilinear map in the literal four
coordinates; original inversion is the actual real-linear adjoint. -/

namespace CannasHarness.Smooth.Ch26CompactSymplectic

open Set Function Matrix
open scoped Matrix Quaternion ContDiff Manifold
noncomputable section
set_option backward.isDefEq.respectTransparency false

attribute [local instance] quaternionRealCoordTopology quaternionRealCoordT2Space
  quaternion_realCoordTopologicalRing quaternion_realCoordContinuousStar

variable {n : Type*} [Fintype n] [DecidableEq n]
local notation "Mat" => Matrix n n ℍ[ℝ]
local notation "G" => unitary Mat
local notation "K" => (spRealSkewModel n)
local notation "V" => SpRealMatrixCoordinates n
local notation "c" => spRealCoordinateLin n
local notation "IK" => 𝓘(ℝ,K)
local notation "IV" => 𝓘(ℝ,V)

theorem spActualGroup_coordinateMul (g h : G) :
    spRealLeftCoordinateCLM (c g.val) (c h.val) = c (g*h).val := by
  rw [spRealLeftCoordinateCLM_apply,LinearEquiv.symm_apply_apply,spRealLeftRep_apply]
  rfl

theorem spActualGroup_coordinateInv (g : G) :
    spRealAdjointCLM (c g.val) = c (g⁻¹).val := by
  rw [spRealAdjointCLM_apply,LinearEquiv.symm_apply_apply,spActualGroup_inv_val]

theorem actualSp_native_mul_smooth :
    letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
    ContMDiff ((IK).prod IK) IK ∞ (fun p : G × G => p.1*p.2) := by
  letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
  apply actualSp_smooth_of_coordinate_readout
  have ha : ContMDiff ((IK).prod IK) IV ∞ (fun p : G × G => c p.1.val) :=
    (actualSp_coordinate_readout_smooth (n := n)).comp contMDiff_fst
  have hb : ContMDiff ((IK).prod IK) IV ∞ (fun p : G × G => c p.2.val) :=
    (actualSp_coordinate_readout_smooth (n := n)).comp contMDiff_snd
  have hm : ContMDiff 𝓘(ℝ,V × V) IV ∞ (fun p : V × V => c ((c).symm p.1*(c).symm p.2)) :=
    (spRealCoordinateMul_smooth (n := n)).contMDiff
  have h := hm.comp (ha.prodMk_space hb)
  change ContMDiff ((IK).prod IK) IV ∞
    (fun p : G × G => c ((c).symm (c p.1.val) * (c).symm (c p.2.val))) at h
  simpa only [LinearEquiv.symm_apply_apply,Submonoid.coe_mul] using h

theorem actualSp_native_inv_smooth :
    letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
    ContMDiff IK IK ∞ (fun q : G => q⁻¹) := by
  letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
  apply actualSp_smooth_of_coordinate_readout
  have hA : ContMDiff IV IV ∞ (spRealAdjointCLM (n := n)) :=
    (spRealAdjointCLM (n := n)).contDiff.contMDiff
  have h := hA.comp (actualSp_coordinate_readout_smooth (n := n))
  change ContMDiff IK IV ∞ (fun g : G => spRealAdjointCLM (c g.val)) at h
  simpa only [spActualGroup_coordinateInv] using h

theorem actualSp_native_lieGroup :
    letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
    LieGroup IK ∞ G := by
  letI : ChartedSpace K G := actualSpTranslatedCayleyAtlas n
  exact { toIsManifold := actualSpTranslatedCayleyManifold n
          contMDiff_mul := actualSp_native_mul_smooth
          contMDiff_inv := actualSp_native_inv_smooth }

#print axioms spActualGroup_coordinateMul
#print axioms spActualGroup_coordinateInv
#print axioms actualSp_native_mul_smooth
#print axioms actualSp_native_inv_smooth
#print axioms actualSp_native_lieGroup

end
end CannasHarness.Smooth.Ch26CompactSymplectic
