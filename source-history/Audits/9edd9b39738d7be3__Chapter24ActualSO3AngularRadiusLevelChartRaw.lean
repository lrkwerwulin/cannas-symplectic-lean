import CannasHarness.Chapter24ActualSO3AngularRadiusLevelChart

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function Filter
open scoped Manifold ContDiff Topology

namespace AuditCannasCh24ActualSO3AngularRadiusLevelChart
open CannasHarness Chapter22ActualSO3CotangentLift Chapter22ActualSO3CotangentExterior
  Chapter24ActualSO3CoadjointLocalSphere Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3AngularRadiusRegular Chapter24ActualSO3AngularRadiusLevelChart

theorem literal_native_regular_level_in_true_kernel_coordinates
    (x : Position) (hx : x ≠ 0) (q : NativeCotangent) (p : ActualAxialOrbit x)
    (hz : actualNativeShiftMoment (q,p) = 0) :
    let hq := actualAngularRadiusSquare_pos_of_shift_zero hx q p hz
    ∃ A : ActualAngularRadiusRegularChart q hq,
      HasFDerivAt (fun u : ActualAngularRadiusKernel q => A.chart.symm (0,u))
        (actualAngularRadiusDifferential q).ker.subtypeL 0 ∧
      actualAngularRadiusKernelParameter A '' actualAngularRadiusKernelWindow A =
        {w : NativeCotangent | cotCoords w ∈ A.chart.source ∧
          actualAngularRadiusSquare w = actualAngularRadiusSquare q} := by
  let hq := actualAngularRadiusSquare_pos_of_shift_zero hx q p hz
  obtain ⟨A⟩ := actualAngularRadius_exists_regular_chart q hq
  exact ⟨A,actualAngularRadiusRegularChart_slice_derivative A,
    actualAngularRadiusKernelParameter_image A⟩

#print axioms literal_native_regular_level_in_true_kernel_coordinates
end AuditCannasCh24ActualSO3AngularRadiusLevelChart
