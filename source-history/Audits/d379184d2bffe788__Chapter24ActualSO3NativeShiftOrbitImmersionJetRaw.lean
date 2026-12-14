import CannasHarness.Chapter24ActualSO3NativeShiftOrbitImmersionJet

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ActualShiftOrbitImmersionJet

open CannasHarness Chapter22ActualSO3GramIdentityChart Chapter22ActualSO3GramAtlas
  Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointNormalPlane Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3AngularRadiusRegular Chapter24ActualSO3AngularRadiusLevelChart
  Chapter24ActualSO3NativeShiftedZeroChart Chapter24ActualSO3NativeShiftLevelInclusion
  Chapter24ActualSO3NativeShiftLevelAction Chapter24ActualSO3NativeShiftOrbitImmersionJet

attribute [local instance] actualSO3GramChartedSpace actualSO3Gram_isManifold

theorem literal_original_diagonal_orbit_and_local_zero_coordinate_jet_injective
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent) (p : ActualAxialOrbit x)
    (hz : actualNativeShiftMoment (q,p) = 0) :
    letI := actualCoadjointRotatedChartedSpace A
    let hq := actualAngularRadiusSquare_pos_of_shift_zero hx q p hz
    let g := actualOrbitRepresentative p
    Injective (show Skew →L[ℝ] ActualShiftTangent x from
      mfderiv (𝓘(ℝ,Skew))
        (ModelWithCorners.prod (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
          (𝓘(ℝ,OrthogonalPlane x)))
        (fun j : G => actualNativeShiftAction j (q,p)) 1) ∧
    (∃ B : ActualAngularRadiusRegularChart q hq,
      (0 : ActualAngularRadiusKernel q) ∈ actualShiftedSliceWindow A B g ∧
      Injective (actualShiftLevelLocalOrbitDerivative A B B g g 1 0)) := by
  letI := actualCoadjointRotatedChartedSpace A
  let hq := actualAngularRadiusSquare_pos_of_shift_zero hx q p hz
  let g := actualOrbitRepresentative p
  refine ⟨actualShiftLevelOrbitDerivative_injective_at_zero A (q,p) hz,?_⟩
  obtain ⟨B⟩ := actualAngularRadius_exists_regular_chart q hq
  have hWin := (actualShiftedSliceInclusion_center A B p hz).1
  have hCal := (actualNativeShiftedZeroChart_center A B p hz).2.2
  exact ⟨B,hWin,actualShiftLevelLocalOrbitDerivative_injective_at_identity A B g hCal 0 hWin⟩

#print axioms literal_original_diagonal_orbit_and_local_zero_coordinate_jet_injective

end AuditCannasCh24ActualShiftOrbitImmersionJet
