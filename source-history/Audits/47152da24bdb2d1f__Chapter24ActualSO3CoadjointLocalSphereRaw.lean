import CannasHarness.Chapter24ActualSO3CoadjointLocalSphere

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
noncomputable section
open Set Function
open scoped ContDiff Manifold

namespace CannasHarness.Chapter24ActualSO3CoadjointLocalSphereRaw
open Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3AxialRiesz Chapter24ActualSO3CoadjointNormalPlane
  Chapter24ActualSO3CoadjointLocalSphere

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem actual_native_orbit_positive_sphere_chart_raw (x : Position) (hx : x ≠ 0) :
    let orbit : Set Position := Set.range (fun g : G =>
      actualDualAxialIdentification.symm (actualSO3Coadjoint g (actualDualAxialIdentification x)))
    let V := (innerSL ℝ x).ker
    ∃ e : OpenPartialHomeomorph orbit V, 0 ∈ e.target ∧
      (e.symm 0).val = x ∧
      ContDiffOn ℝ ∞ (fun u => (e.symm u).val) e.target ∧
      HasFDerivAt (fun u => (e.symm u).val) V.subtypeL 0 ∧
      {y : Position | ∃ p ∈ e.source, p.val = y} =
        {y : Position | inner ℝ y y = inner ℝ x x ∧
          0 < inner ℝ x y ∧ axialPlaneProjection x hx y ∈ e.target} := by
  obtain ⟨P⟩ := actual_so3_coadjoint_exists_local_sphere_patch x hx
  let e := P.localOrbitChart
  have h0 : (e.symm 0).val = P.parameter 0 := by
    have hu : (0 : OrthogonalPlane x) ∈ P.coordinates := P.center_coordinates
    change (P.localOrbitChart.symm 0).val = P.parameter 0
    exact P.localOrbitChart_inverse_ambient_apply 0 hu
  refine ⟨e,P.center_coordinates,h0.trans P.parameter_center,
    P.localOrbitChart_inverse_ambient_smooth,P.localOrbitChart_inverse_ambient_center_tangent,?_⟩
  ext y
  constructor
  · rintro ⟨p,hp,rfl⟩
    have hs : p.val ∈ Set.range (actualAxialCoadjointOrbit x) ∩
        axialSphereWindow x hx P.coordinates := ⟨p.property,hp⟩
    rw [P.true_orbit_intersection,← P.positive_sphere_intersection] at hs
    exact ⟨hs.1,hs.2⟩
  · intro h
    have hs : y ∈ {z : Position | inner ℝ z z = inner ℝ x x} ∩
        axialSphereWindow x hx P.coordinates := ⟨h.1,h.2⟩
    rw [P.positive_sphere_intersection,← P.true_orbit_intersection] at hs
    exact ⟨⟨y,hs.1⟩,hs.2,rfl⟩

#print axioms actual_native_orbit_positive_sphere_chart_raw
end CannasHarness.Chapter24ActualSO3CoadjointLocalSphereRaw
