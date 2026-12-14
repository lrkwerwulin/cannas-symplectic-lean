import CannasHarness.Chapter24ActualSO3CoadjointNormalPlane

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Matrix
open scoped Matrix Matrix.Norms.Operator Manifold ContDiff Topology

namespace CannasHarness.Chapter24ActualSO3CoadjointNormalPlaneRaw
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentJoint Chapter22ActualSO3AxialRiesz
  Chapter24ActualSO3CoadjointNormalPlane

local notation "IG" => (𝓘(ℝ,Skew))
local notation "IP" => (𝓘(ℝ,Position))
attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem original_so3_coadjoint_native_plane_rank_raw
    (ξ : NativeSkewDual) (hξ : ξ ≠ 0) :
    let D := mfderiv IG IP
      (fun g : G => actualDualAxialIdentification.symm (actualSO3Coadjoint g ξ)) (1 : G)
    Set.range (fun A : Skew => (show Position from D A)) =
      {v : Position | inner ℝ (actualDualAxialIdentification.symm ξ) v = 0} ∧
      Module.finrank ℝ D.toLinearMap.range = 2 := by
  let x := actualDualAxialIdentification.symm ξ
  have he : actualDualAxialIdentification x = ξ := actualDualAxialIdentification.apply_symm_apply ξ
  have hx : x ≠ 0 := by
    intro hz
    apply hξ
    rwa [hz,map_zero,eq_comm] at he
  have hForm : (fun g : G => actualDualAxialIdentification.symm (actualSO3Coadjoint g ξ)) =
      actualAxialCoadjointOrbit x := by
    funext g
    exact congrArg (fun z => actualDualAxialIdentification.symm (actualSO3Coadjoint g z)) he.symm
  change (Set.range (fun A : Skew => (show Position from mfderiv IG IP
      (fun g : G => actualDualAxialIdentification.symm (actualSO3Coadjoint g ξ)) (1 : G) A)) =
    {v : Position | inner ℝ x v = 0}) ∧
    Module.finrank ℝ ((mfderiv IG IP
      (fun g : G => actualDualAxialIdentification.symm (actualSO3Coadjoint g ξ)) (1 : G)).toLinearMap.range) = 2
  rw [hForm]
  exact ⟨actualAxialCoadjointOrbit_range_one x hx,actualAxialCoadjointOrbit_rank_one x hx⟩

#print axioms original_so3_coadjoint_native_plane_rank_raw
end CannasHarness.Chapter24ActualSO3CoadjointNormalPlaneRaw
