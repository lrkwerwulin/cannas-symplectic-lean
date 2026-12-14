import CannasHarness.Chapter24ActualSO3CoadjointRotatedAtlas

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold

namespace CannasHarness.Chapter24ActualSO3CoadjointRotatedAtlasRaw
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3CotangentLift
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas

theorem original_so3_actual_overlap_rotation_raw {x : Position} {hx : x ≠ 0}
    (A : NativeSO3CoadjointSpherePatch x hx) (g h : G) :
    let B := rotatedNativeOrbitChart A g
    let C := rotatedNativeOrbitChart A h
    let D := (B.symm.trans C).source
    D = A.coordinates ∩ B.symm ⁻¹' C.source ∧
      (∀ u ∈ D, (B.symm.trans C) u =
        axialPlaneProjection x hx (rotationCLM (h⁻¹*g) (A.parameter u))) ∧
      ContDiffOn ℝ ∞ (B.symm.trans C) D := by
  obtain ⟨he,hq,hs⟩ := rotatedNativeOrbitChart_overlap A g h
  exact ⟨he,(fun _ hu => hq hu),hs⟩

theorem original_so3_native_whole_orbit_atlas_raw {x : Position} {hx : x ≠ 0}
    (A : NativeSO3CoadjointSpherePatch x hx) :
    letI := actualCoadjointRotatedChartedSpace A
    (⋃ g : G, (rotatedNativeOrbitChart A g).source) = (univ : Set (ActualAxialOrbit x)) ∧
      (∀ y : ActualAxialOrbit x, chartAt (OrthogonalPlane x) y y = 0) ∧
      IsManifold 𝓘(ℝ,OrthogonalPlane x) ∞ (ActualAxialOrbit x) ∧
      ContMDiff 𝓘(ℝ,OrthogonalPlane x) 𝓘(ℝ,Position) ∞
        (Subtype.val : ActualAxialOrbit x → Position) := by
  exact ⟨actualCoadjointRotated_open_cover A,actualCoadjointRotated_chartAt_center A,
    actualCoadjointRotated_isManifold A,actualCoadjointRotated_inclusion_smooth A⟩

#print axioms original_so3_actual_overlap_rotation_raw
#print axioms original_so3_native_whole_orbit_atlas_raw
end CannasHarness.Chapter24ActualSO3CoadjointRotatedAtlasRaw
