import CannasHarness.Chapter24ActualSO3NativeShiftLevelInclusion

set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false

noncomputable section
open Set Function
open scoped Manifold ContDiff Matrix Matrix.Norms.Operator Topology

namespace AuditCannasCh24NativeShiftLevelInclusion

open CannasHarness Chapter22ActualSO3GramAdjoint Chapter22ActualSO3CotangentLift
  Chapter22ActualSO3CotangentExterior Chapter24ActualSO3CoadjointLocalSphere
  Chapter24ActualSO3CoadjointRotatedAtlas Chapter24ActualSO3ShiftedProduct
  Chapter24ActualSO3AngularRadiusRegular Chapter24ActualSO3AngularRadiusLevelChart
  Chapter24ActualSO3NativeShiftedZeroChart Chapter24ActualSO3NativeShiftRegular
  Chapter24ActualSO3NativeShiftLevelInclusion

local instance rawLevelKernelNormed (r : NativeCotangent) :
    NormedAddCommGroup (ActualAngularRadiusKernel r) :=
  Submodule.normedAddCommGroup (actualAngularRadiusDifferential r).ker
local instance rawLevelKernelSpace (r : NativeCotangent) :
    NormedSpace ℝ (ActualAngularRadiusKernel r) :=
  Submodule.normedSpace (actualAngularRadiusDifferential r).ker

theorem literal_local_native_shifted_zero_level_has_full_kernel_tangent
    (x : Position) (hx : x ≠ 0) (A : NativeSO3CoadjointSpherePatch x hx)
    (q : NativeCotangent) (p : ActualAxialOrbit x)
    (h0 : actualNativeShiftMoment (q,p) = 0) :
    letI := actualCoadjointRotatedChartedSpace A
    let hq := actualAngularRadiusSquare_pos_of_shift_zero hx q p h0
    let g := actualOrbitRepresentative p
    ∃ B : ActualAngularRadiusRegularChart q hq,
      (0 : ActualAngularRadiusKernel q) ∈ actualShiftedSliceWindow A B g ∧
      actualShiftedSliceInclusion A B g 0 = (q,p) ∧
      ContMDiffOn (𝓘(ℝ,ActualAngularRadiusKernel q))
        (ModelWithCorners.prod (ModelWithCorners.prod (𝓘(ℝ,Position)) (𝓘(ℝ,Cov)))
          (𝓘(ℝ,OrthogonalPlane x))) ∞
        (actualShiftedSliceInclusion A B g) (actualShiftedSliceWindow A B g) ∧
      Injective (actualShiftedSliceDerivative A B g 0) ∧
      (actualShiftedSliceDerivative A B g 0).toLinearMap.range =
        (actualNativeShiftDifferential A (q,p)).ker := by
  letI := actualCoadjointRotatedChartedSpace A
  let hq := actualAngularRadiusSquare_pos_of_shift_zero hx q p h0
  let g := actualOrbitRepresentative p
  obtain ⟨B⟩ := actualAngularRadius_exists_regular_chart q hq
  obtain ⟨hWin,hIn⟩ := actualShiftedSliceInclusion_center A B p h0
  have hr : actualAngularRadiusSquare q = inner ℝ x x :=
    (actualNativeShiftedZeroChart_center A B p h0).2.2
  refine ⟨B,hWin,hIn,actualShiftedSliceInclusion_smooth A B g,
    actualShiftedSliceDerivative_injective A B g 0 hWin,?_⟩
  have hK := actualShiftedSliceDerivative_range_eq_kernel A B g hr 0 hWin
  rwa [hIn] at hK

#print axioms literal_local_native_shifted_zero_level_has_full_kernel_tangent

end AuditCannasCh24NativeShiftLevelInclusion
