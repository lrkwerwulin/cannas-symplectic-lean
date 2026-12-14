import CannasHarness.Chapter24ActualSO3NativeShiftedZeroChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Matrix
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24ActualSO3NativeShiftedZeroChart
open CannasHarness Chapter22ActualSO3CotangentLift Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3AngularRadiusRegular Chapter24ActualSO3AngularRadiusLevelChart
  Chapter24ActualSO3NativeShiftedZeroChart

theorem literal_zero_subset_is_actual_native_chart_zero_plane
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent) (p : ActualAxialOrbit x) (hz : actualNativeShiftMoment (q,p) = 0) :
    ∃ C : OpenPartialHomeomorph (NativeCotangent × ActualAxialOrbit x)
          ((ℝ × (actualAngularRadiusDifferential q).ker) × OrthogonalPlane x),
      (q,p) ∈ C.source ∧ C (q,p) = 0 ∧
      C '' (C.source ∩ {w | actualNativeShiftMoment w = 0}) =
        C.target ∩ {u | u.1.1 = 0 ∧ u.2 = 0} := by
  let hq := actualAngularRadiusSquare_pos_of_shift_zero hx q p hz
  obtain ⟨B⟩ := actualAngularRadius_exists_regular_chart q hq
  let g := actualOrbitRepresentative p
  have hc := actualNativeShiftedZeroChart_center A B p hz
  exact ⟨actualNativeShiftedZeroChart A B g,hc.1,hc.2.1,
    actualNativeShiftedZeroChart_image A B g hc.2.2⟩

#print axioms literal_zero_subset_is_actual_native_chart_zero_plane
end AuditCannasCh24ActualSO3NativeShiftedZeroChart
